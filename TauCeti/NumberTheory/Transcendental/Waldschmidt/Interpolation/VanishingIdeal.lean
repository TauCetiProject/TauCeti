/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.HilbertFunction
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# The coset ideals are vanishing ideals

On `G = 𝔾ₐᵐ × 𝔾ₘ`, written on `K[z₀, …, zₙ, Y]` with torus coordinate `Y` (the variable `none`),
the coset ideal `J(u, a) = (L(z) - L(u) : L ∈ U^⊥) + (Y^N - a^N)` of the algebraic subgroup
`U × μ_N` (`Submodule.waldschmidtCosetIdeal`) is defined by generators, and its zero locus is the
set of `(z, y)` with `z - u ∈ U` and `y^N = a^N` (`Submodule.zeroLocus_waldschmidtCosetIdeal`);
for `a ≠ 0` and `N ≥ 1` this is the coset `(u, a) · (U × μ_N)`. This file proves that the coset
ideal is the full vanishing ideal of its zero locus when `K` is algebraically closed and either
`N ≤ 1`, or `N` is invertible in `K` and `a ≠ 0`. Hence, for `N ≥ 1`, the ideals `I(Σ + G*)` of
finite unions of cosets, to which Wüstholz's lemma is applied in the zero estimate of Waldschmidt's
rank argument (W00 §9.2.3, from Theorem 8.18), are the intersections of coset ideals whose Hilbert
functions are computed in
`TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.HilbertFunction`, and vanishing on
such a union becomes membership in such an intersection. For `N = 0` the results here concern the
zero locus `(u + U) × K`, which is larger than the coset `(u + U) × 𝔾ₘ`; as `K` is infinite, both
have the same vanishing ideal, but this is not proved here.

By the affine change of coordinates `TauCeti.exists_waldschmidtCosetIdeal_eq_comap`, the coset
ideal is the preimage of the ideal `(Y^N - a^N)` of `K[x₁, …, xₑ, Y]` under a ring map, where
`e = dim U`. Preimages preserve primality and radicality, so over any field:

* for `N ≤ 1` the coset ideal is prime (`Submodule.isPrime_waldschmidtCosetIdeal`): `Y^0 - a^0 = 0`
  generates `⊥` in a domain, and `Y - a` is a prime element. For `a ≠ 0` and `K` algebraically
  closed, for `N = 1` this is the ideal of the coset `(u, a) · (U × {1})` of the connected algebraic
  subgroup `U × {1}`, and for `N = 0` it is the ideal of `(u + U) × K`;
* if `N` is invertible in `K` and `a ≠ 0`, the coset ideal is radical
  (`Submodule.isRadical_waldschmidtCosetIdeal`): `X^N - a^N` is then a separable polynomial over
  `K[x₁, …, xₑ]`, hence squarefree in the unique factorization domain `K[x₁, …, xₑ, Y]`.

Under either of these two hypotheses, over an algebraically closed field the Nullstellensatz
identifies the coset ideal with the vanishing ideal of its zero locus
(`Submodule.vanishingIdeal_zeroLocus_waldschmidtCosetIdeal`). Likewise, over such a field, if
`N ≤ 1`, or `N` is invertible in `K` and every `a i` is nonzero, an intersection of coset ideals
`J(u i, a i)` of `U × μ_N`, finite or not, is the vanishing ideal of the union of their zero loci
(`Submodule.vanishingIdeal_iUnion_zeroLocus_waldschmidtCosetIdeal`). In particular, over an
algebraically closed field in which `N = 0` or `N` is invertible, for `a ≠ 0` the coset ideal
`J(u, a)` of `U × μ_N` equals the intersection of the coset ideals of `U × {1}` at the points
`(u, ζ a)`, `ζ^N = 1` (`Submodule.iInf_waldschmidtCosetIdeal_one_eq`); geometrically, for `N ≥ 1`
the coset `(u, a) · (U × μ_N)` is the union of the cosets `(u, ζ a) · (U × {1})` of the connected
component `U × {1}`.

The hypotheses cannot be dropped: for `N ≥ 2` the ideal `(Y^N)` is not radical, and in
characteristic `p` neither is `(Y^p - a^p) = ((Y - a)^p)`.

As the ring map of this change of coordinates is onto, the quotient by the coset ideal is
`K[x₁, …, xₑ, Y] ⧸ (Y^N - a^N)`, over any field. It has the dimension of `U × μ_N`
(`Submodule.ringKrullDim_quotient_waldschmidtCosetIdeal`): `e + 1` for `N = 0`, where
`Y^0 - a^0 = 0`, and `e` for `N ≥ 1`, where `Y^N - a^N` is nonzero and lowers the dimension, while
setting `Y = a` maps the quotient onto `K[x₁, …, xₑ]`.

## Main results

* `Submodule.zeroLocus_waldschmidtCosetIdeal`: the zero locus of a coset ideal.
* `Submodule.isPrime_waldschmidtCosetIdeal`: for `N ≤ 1` the coset ideal is prime.
* `Submodule.isRadical_waldschmidtCosetIdeal`: for `N ≤ 1`, or `N` invertible and `a ≠ 0`, the
  coset ideal is radical.
* `Submodule.ringKrullDim_quotient_waldschmidtCosetIdeal`: the quotient by the coset ideal of
  `U × μ_N` has dimension `dim U + 1` if `N = 0` and `dim U` otherwise.
* `Submodule.vanishingIdeal_zeroLocus_waldschmidtCosetIdeal`: over an algebraically closed field,
  for `N ≤ 1`, or `N` invertible and `a ≠ 0`, the coset ideal is the vanishing ideal of its zero
  locus.
* `Submodule.vanishingIdeal_iUnion_zeroLocus_waldschmidtCosetIdeal`: over an algebraically closed
  field, for `N ≤ 1`, or `N` invertible and every `a i ≠ 0`, the vanishing ideal of a union of zero
  loci of coset ideals is the intersection of the coset ideals.
* `Submodule.iInf_waldschmidtCosetIdeal_one_eq`: over an algebraically closed field, for `N = 0`
  or `N` invertible, and `a ≠ 0`, the coset ideal of `U × μ_N` is the intersection of the coset
  ideals of `U × {1}` at the points `(u, ζ a)`, `ζ^N = 1`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.1, Proposition 5.6, §8.3.3, Theorem 8.18 (chapters by D. Roy), and §9.2.3,
  Proposition 9.16.
-/

public section

open MvPolynomial Module

namespace Submodule

variable {n : ℕ} {K : Type*} [Field K] {U : Submodule K (Fin (n + 1) → K)} {N : ℕ}
  {u : Fin (n + 1) → K} {a : K}

/-- The zero locus of the coset ideal `J(u, a)` of `U × μ_N` is the set of points `(z, y)` with
`z - u ∈ U` and `y^N = a^N`. For `a ≠ 0` and `N ≥ 1` this is the coset `(u, a) · (U × μ_N)`; for
`N = 0` it is `(u + U) × K`. -/
@[simp]
theorem zeroLocus_waldschmidtCosetIdeal :
    zeroLocus K (U.waldschmidtCosetIdeal N u a) =
      {x | (fun i ↦ x (some i)) - u ∈ U ∧ x none ^ N = a ^ N} := by
  ext x
  refine Iff.trans ?_ (waldschmidtCosetIdeal_le_ker_eval_iff x)
  simp [le_iff_mem_imp_mem]

/-- **The ideals of cosets of connected subgroups are prime.** For `N ≤ 1`, the coset ideal of
`U × μ_N`, generated by the polynomials `L(z) - L(u)`, `L ∈ U^⊥`, together with `0` (`N = 0`) or
`Y - a` (`N = 1`), is prime. When `K` is algebraically closed and `a ≠ 0`, these are the ideals of
the cosets of the connected algebraic subgroups `U × 𝔾ₘ` (`N = 0`) and `U × {1}` (`N = 1`). -/
theorem isPrime_waldschmidtCosetIdeal (hN : N ≤ 1) : (U.waldschmidtCosetIdeal N u a).IsPrime := by
  obtain ⟨Ψ, -, hJ⟩ := TauCeti.exists_waldschmidtCosetIdeal_eq_comap U N u a
  rw [hJ]
  refine Ideal.IsPrime.comap _ (hK := ?_)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hN with rfl | rfl
  · simpa using Ideal.isPrime_bot
  -- `Y - a` is prime in `K[x, Y] ≃ K[x][X]`, where it is `X - a`.
  refine Ideal.isPrime_span_singleton_of_prime
    ((MulEquiv.prime_iff (optionEquivLeft K (Fin (finrank K U)))).1 ?_)
  simpa [optionEquivLeft_X_none, optionEquivLeft_C] using Polynomial.prime_X_sub_C (C a)

/-- **The coset ideals are radical.** If `N ≤ 1`, or `N` is invertible in `K` and `a ≠ 0`, the
coset ideal of `U × μ_N` at `(u, a)` is radical. -/
theorem isRadical_waldschmidtCosetIdeal (h : N ≤ 1 ∨ (N : K) ≠ 0 ∧ a ≠ 0) :
    (U.waldschmidtCosetIdeal N u a).IsRadical := by
  rcases h with hN | ⟨hN, ha⟩
  · exact (isPrime_waldschmidtCosetIdeal hN).isRadical
  obtain ⟨Ψ, -, hJ⟩ := TauCeti.exists_waldschmidtCosetIdeal_eq_comap U N u a
  rw [hJ]
  refine Ideal.IsRadical.comap _ (isRadical_iff_span_singleton.1 (Squarefree.isRadical ?_))
  -- In `K[x, Y] ≃ R[X]`, `R = K[x]`, the polynomial `Y^N - a^N` is `X^N - a^N`, separable since
  -- `N` and `a^N` are units of `R`, hence squarefree.
  set R := MvPolynomial (Fin (finrank K U)) K
  have hc : IsUnit (C (a ^ N) : R) := (isUnit_iff_ne_zero.2 (pow_ne_zero N ha)).map C
  have hN' : IsUnit (N : R) := by simpa using (isUnit_iff_ne_zero.2 hN).map (C : K →+* R)
  have hsep := Polynomial.separable_X_pow_sub_C_unit hc.unit hN'
  rw [IsUnit.unit_spec] at hsep
  rw [← TauCeti.squarefree_map_iff (optionEquivLeft K (Fin (finrank K U))),
    optionEquivLeft_X_none_pow_sub_C]
  exact hsep.squarefree

/-- **The dimension of a coset.** The quotient by the coset ideal of `U × μ_N` has the dimension
of `U × μ_N`: `dim U + 1` if `N = 0`, and `dim U` otherwise. -/
theorem ringKrullDim_quotient_waldschmidtCosetIdeal (U : Submodule K (Fin (n + 1) → K))
    (N : ℕ) (u : Fin (n + 1) → K) (a : K) :
    ringKrullDim (MvPolynomial (Option (Fin (n + 1))) K ⧸ U.waldschmidtCosetIdeal N u a) =
      ((Module.finrank K U + if N = 0 then 1 else 0 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨Ψ, hΨ, hJ⟩ := TauCeti.exists_waldschmidtCosetIdeal_eq_comap U N u a
  set S := MvPolynomial (Option (Fin (Module.finrank K U))) K
  -- The ring map `Ψ` of the change of coordinates is onto, so the quotient is
  -- `K[x₁, …, xₑ, Y] ⧸ (Y^N - a^N)`.
  have hsurj : Function.Surjective Ψ := fun f ↦ by
    obtain ⟨D, hD⟩ := f.exists_mem_multiWeightFiltration (TauCeti.waldschmidtWeight _)
    rw [← hΨ D] at hD
    obtain ⟨g, -, hg⟩ := hD
    exact ⟨g, hg⟩
  set I : Ideal S := Ideal.span {X none ^ N - C (a ^ N)}
  have hsurj' : Function.Surjective
      ((Ideal.Quotient.mk I).comp (Ψ : MvPolynomial (Option (Fin (n + 1))) K →+* S)) :=
    Ideal.Quotient.mk_surjective.comp hsurj
  have hker : RingHom.ker
      ((Ideal.Quotient.mk I).comp (Ψ : MvPolynomial (Option (Fin (n + 1))) K →+* S)) =
      U.waldschmidtCosetIdeal N u a := by
    rw [hJ, ← RingHom.comap_ker, Ideal.mk_ker]
  rw [← hker, ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj')]
  have hS : ringKrullDim S = (Module.finrank K U + 1 : ℕ) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  split_ifs with hN
  · -- For `N = 0` the polynomial `Y^0 - a^0` is zero.
    have hI : I = ⊥ := by simp [I, hN]
    rw [hI, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S), hS]
  -- For `N ≥ 1` the polynomial `Y^N - a^N` is nonzero, so it lowers the dimension.
  have hne : (X none ^ N - C (a ^ N) : S) ≠ 0 := by
    rw [← (optionEquivLeft K _).injective.ne_iff, optionEquivLeft_X_none_pow_sub_C, map_zero]
    exact Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hN) _
  have hlt := MvPolynomial.ringKrullDim_quotient_lt_natCard_of_ne_bot
    (mt Ideal.span_singleton_eq_bot.mp hne : I ≠ ⊥)
  rw [Finite.card_option, Nat.card_fin, Nat.cast_add_one, ENat.WithBot.lt_add_one_iff] at hlt
  rw [add_zero]
  refine le_antisymm hlt ?_
  -- Setting `Y = a` maps the quotient onto `K[x₁, …, xₑ]`, as `Y - a` divides `Y^N - a^N`.
  let φ : S →+* MvPolynomial (Fin (Module.finrank K U)) K :=
    (Polynomial.evalRingHom (C a)).comp (optionEquivLeft K (Fin (Module.finrank K U))).toRingHom
  have hφ : Function.Surjective φ := fun f ↦
    ⟨(optionEquivLeft K _).symm (Polynomial.C f), by simp [φ]⟩
  have hφI (P : S) (hP : P ∈ I) : φ P = 0 := by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton'.mp hP
    refine (map_mul φ _ _).trans (mul_eq_zero_of_right _ ?_)
    change Polynomial.eval (C a) (optionEquivLeft K _ (X none ^ N - C (a ^ N))) = 0
    rw [optionEquivLeft_X_none_pow_sub_C]
    simp
  have hdim :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective I hφI hφ)
  rwa [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hdim

variable [IsAlgClosed K]

/-- **The coset ideal is the vanishing ideal of the coset.** Over an algebraically closed field, if
`N ≤ 1`, or `N` is invertible in `K` and `a ≠ 0`, the polynomials vanishing on the zero locus of
the coset ideal `J(u, a)` of `U × μ_N` (described by `Submodule.zeroLocus_waldschmidtCosetIdeal`;
for `a ≠ 0` and `N ≥ 1` it is the coset `(u, a) · (U × μ_N)`) are exactly the members of
`J(u, a)`. -/
theorem vanishingIdeal_zeroLocus_waldschmidtCosetIdeal (h : N ≤ 1 ∨ (N : K) ≠ 0 ∧ a ≠ 0) :
    vanishingIdeal K (zeroLocus K (U.waldschmidtCosetIdeal N u a)) =
      U.waldschmidtCosetIdeal N u a := by
  rw [vanishingIdeal_zeroLocus_eq_radical, (isRadical_waldschmidtCosetIdeal h).radical]

/-- **The ideal of a union of cosets.** Over an algebraically closed field, if `N ≤ 1`, or `N` is
invertible in `K` and every `a i` is nonzero, the intersection of the coset ideals `J(u i, a i)`
of `U × μ_N` is the vanishing ideal of the union of their zero loci, which for `a i ≠ 0` and
`N ≥ 1` are the cosets `(u i, a i) · (U × μ_N)`. For finitely many cosets and `N ≥ 1`, these are
the ideals `I(Σ + G*)` of W00, Theorem 8.18. For `N = 0` the zero loci are `(u i + U) × K` rather
than the cosets `(u i + U) × 𝔾ₘ`; as `K` is infinite they have the same vanishing ideals, but this
is not proved here. -/
theorem vanishingIdeal_iUnion_zeroLocus_waldschmidtCosetIdeal {ι : Type*}
    {u : ι → Fin (n + 1) → K} {a : ι → K} (h : N ≤ 1 ∨ (N : K) ≠ 0 ∧ ∀ i, a i ≠ 0) :
    vanishingIdeal K (⋃ i, zeroLocus K (U.waldschmidtCosetIdeal N (u i) (a i))) =
      ⨅ i, U.waldschmidtCosetIdeal N (u i) (a i) :=
  (zeroLocus_vanishingIdeal_galoisConnection.u_iInf
    (f := fun i ↦ OrderDual.toDual (zeroLocus K (U.waldschmidtCosetIdeal N (u i) (a i))))).trans
    (iInf_congr fun i ↦
      vanishingIdeal_zeroLocus_waldschmidtCosetIdeal (h.imp_right fun h ↦ ⟨h.1, h.2 i⟩))

/-- **Decomposition into cosets of the connected component.** Over an algebraically closed field
in which `N` is invertible or `N = 0`, for `a ≠ 0` the coset ideal of `U × μ_N` at `(u, a)` is the
intersection of the coset ideals of `U × {1}` at the points `(u, ζ a)`, `ζ^N = 1`. Geometrically,
for `N ≥ 1` the coset `(u, a) · (U × μ_N)` is the union of the cosets `(u, ζ a) · (U × {1})` of its
connected component `U × {1}`; for `N = 0` every `ζ` qualifies and both sides are the ideal of
`(u + U) × K`. -/
theorem iInf_waldschmidtCosetIdeal_one_eq (hN : N = 0 ∨ (N : K) ≠ 0) (ha : a ≠ 0) :
    ⨅ ζ : {ζ : K // ζ ^ N = 1}, U.waldschmidtCosetIdeal 1 u (ζ * a) =
      U.waldschmidtCosetIdeal N u a := by
  rw [← vanishingIdeal_iUnion_zeroLocus_waldschmidtCosetIdeal (.inl le_rfl),
    ← vanishingIdeal_zeroLocus_waldschmidtCosetIdeal (hN.imp (·.le.trans zero_le_one) (⟨·, ha⟩))]
  congr 1
  ext x
  simp only [zeroLocus_waldschmidtCosetIdeal, Set.mem_iUnion, Set.mem_ofPred_eq, pow_one,
    Subtype.exists, exists_prop]
  -- `y^N = a^N` exactly when `y = ζ a` with `ζ = y / a` an `N`-th root of unity.
  constructor
  · rintro ⟨ζ, hζN, hx, hy⟩
    exact ⟨hx, by rw [hy, mul_pow, hζN, one_mul]⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x none / a, by rw [div_pow, hy, div_self (pow_ne_zero N ha)], hx,
      (div_mul_cancel₀ _ ha).symm⟩

end Submodule
