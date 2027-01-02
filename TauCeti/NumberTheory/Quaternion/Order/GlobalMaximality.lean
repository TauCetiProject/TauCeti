/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Order.ReducedDiscriminant
public import TauCeti.NumberTheory.Quaternion.Ramification.Discriminant
import TauCeti.NumberTheory.Quaternion.Order.Completion
import TauCeti.NumberTheory.Quaternion.Order.LocalDiscriminant
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Multiplicity
import TauCeti.RingTheory.DedekindDomain.AdicValuation.TensorFractionField
import TauCeti.RingTheory.Ideal.Span.Image

/-!
# The maximality criterion for orders of a quaternion algebra over a number field

Let `B = ℍ[F,a,b]` be a quaternion algebra over a number field `F`, with `a` and `b` nonzero. An
`𝓞 F`-order `O` of `B` is maximal if and only if its reduced discriminant is the discriminant of
`B`, the product of the prime ideals at which `B` is ramified:

  `O` is maximal `↔ discrd O = disc B`.

Over `ℚ` the criterion for `ℤ`-orders is `discrd O = D ℤ`, with `D` the product of the ramified
primes. So maximality can be read off a basis, all maximal orders of `B` have the same reduced
discriminant, and the quotient of `discrd O` by `disc B` measures how far `O` is from being maximal.

Both sides are local. An order is maximal exactly when its completions are
(`TauCeti.QuaternionAlgebra.isMaximalOrder_iff_forall_isMaximalOrder_quaternionCompletion`), the
reduced discriminant commutes with completion
(`IsDedekindDomain.HeightOneSpectrum.latticeCubic_quaternionCompletion`), and fractional ideals are
determined by their completions. At a prime `v`, the completion of `B` is a division algebra or is
split, and the maximal orders of `B_v` are the orders with reduced discriminant the maximal ideal in
the first case
(`TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_maximalIdeal`) and the unit ideal in
the second (`TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_one`).

The local form of the criterion holds over every Dedekind domain with finite residue fields and
fraction field of characteristic other than two, for instance over localizations of `𝓞 F`, again for
nonzero `a` and `b`.

## Main results

* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_forall_span_latticeCubic_eq`: over a Dedekind domain
  `A` with finite residue fields and fraction field of characteristic other than two, an order of
  `ℍ[F,a,b]`, with `a` and `b` nonzero, is maximal exactly when its reduced discriminant generates
  in each completion the maximal ideal of `𝒪_v` if `B_v` is a division algebra, and `𝒪_v`
  otherwise.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_discIdeal`: over a number field, `O`
  is maximal exactly when `discrd O = disc B`.
* `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_latticeCubic_eq_span_discNat`: over `ℚ`, a `ℤ`-order
  `O` is maximal exactly when `discrd O = D ℤ`, and
  `TauCeti.QuaternionAlgebra.isMaximalOrder_iff_discrdNat_eq`: exactly when the positive generator
  of `discrd O` is `D`.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288 (2021), Theorem 15.5.5.
-/

public section

open IsDedekindDomain NumberField TauCeti.IntegralOrder QuaternionAlgebra TensorProduct
open Submodule (span)
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

section Dedekind

variable {A F : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] {a b : F}

open Classical in
/-- **Maximal orders in terms of local reduced discriminants.** Let `A` be a Dedekind domain with
finite residue fields whose fraction field `F` has characteristic other than two, and let `a` and
`b` be nonzero elements of `F`. An `A`-order of `ℍ[F,a,b]` is maximal exactly when, for every prime
`v`, its reduced discriminant generates in `F_v` the maximal ideal of `𝒪_v` if `ℍ[F_v,a,b]` is a
division algebra, and the unit ideal otherwise. -/
theorem isMaximalOrder_iff_forall_span_latticeCubic_eq [NeZero (2 : F)]
    [∀ v : HeightOneSpectrum A, Finite (A ⧸ v.asIdeal)] (ha : a ≠ 0) (hb : b ≠ 0)
    {Λ : Subalgebra A ℍ[F,a,b]} (hΛ : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ ∀ v : HeightOneSpectrum A,
      span (v.adicCompletionIntegers F)
          (algebraMap F (v.adicCompletion F) '' latticeCubic (Subalgebra.toSubmodule Λ)) =
        Submodule.map (Algebra.linearMap (v.adicCompletionIntegers F) (v.adicCompletion F))
          (if IsDomain ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b] then
            IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) else ⊤) := by
  rw [isMaximalOrder_iff_forall_isMaximalOrder_quaternionCompletion hΛ (fun _ ↦ rfl)
    (fun _ ↦ map_zero _) fun _ ↦ rfl]
  refine forall_congr' fun v ↦ ?_
  rw [← v.latticeCubic_quaternionCompletion rfl (map_zero _) rfl]
  have hv := v.isOrder_quaternionCompletion rfl (map_zero _) rfl hΛ
  split_ifs with h
  · exact isMaximalOrder_iff_latticeCubic_eq_maximalIdeal hv
  · have h2 : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero <|
      map_ofNat (algebraMap F (v.adicCompletion F)) 2 ▸ (map_ne_zero _).2 (two_ne_zero' F)
    obtain ⟨e⟩ := (nonempty_algEquiv_matrix_iff_not_anisotropic_normForm
      (Units.mk0 _ ((map_ne_zero (algebraMap F (v.adicCompletion F))).2 ha))
      (Units.mk0 _ ((map_ne_zero (algebraMap F (v.adicCompletion F))).2 hb))).2
      fun h' ↦ h ((isDomain_iff_anisotropic_normForm _ _ _).2 h')
    rw [Submodule.map_top, ← Submodule.one_eq_range]
    exact isMaximalOrder_iff_latticeCubic_eq_one e hv

/-- The maximality criterion, for nonzero `a` and `b`, against a squarefree ideal whose prime
divisors are the primes at which the algebra does not split. -/
private theorem isMaximalOrder_iff_latticeCubic_eq_map [NeZero (2 : F)]
    [∀ v : HeightOneSpectrum A, Finite (A ⧸ v.asIdeal)] (hA : ¬IsField A) (ha : a ≠ 0) (hb : b ≠ 0)
    {I : Ideal A} (hI : Squarefree I) (hIv : ∀ v : HeightOneSpectrum A, I ≤ v.asIdeal ↔
      IsDomain ℍ[v.adicCompletion F,algebraMap F _ a,algebraMap F _ b])
    {Λ : Subalgebra A ℍ[F,a,b]} (hΛ : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ latticeCubic (Subalgebra.toSubmodule Λ) =
      Submodule.map (Algebra.linearMap A F) I := by
  classical
  rw [isMaximalOrder_iff_forall_span_latticeCubic_eq ha hb hΛ,
    eq_iff_forall_span_adicCompletionIntegers_eq hA]
  refine forall_congr' fun v ↦ ?_
  rw [Ideal.span_image_map_linearMap]
  split_ifs with h
  · rw [v.map_adicCompletionIntegers_eq_maximalIdeal_of_squarefree F hI ((hIv v).2 h)]
  · rw [(v.map_adicCompletionIntegers_eq_top_iff F).2 (mt (hIv v).1 h)]

end Dedekind

section NumberField

variable {F : Type*} [Field F] [NumberField F] {a b : Fˣ}

/-- **The maximality criterion** (Voight, Theorem 15.5.5). Over a number field `F`, an `𝓞 F`-order
of `ℍ[F,a,b]` is maximal exactly when its reduced discriminant is the discriminant of `ℍ[F,a,b]`,
the product of the prime ideals at which `ℍ[F,a,b]` is ramified. -/
theorem isMaximalOrder_iff_latticeCubic_eq_discIdeal {Λ : Subalgebra (𝓞 F) ℍ[F,(a : F),(b : F)]}
    (hΛ : IsOrder F Λ) :
    IsMaximalOrder F Λ ↔ latticeCubic (Subalgebra.toSubmodule Λ) =
      Submodule.map (Algebra.linearMap (𝓞 F) F) (discIdeal a b) := by
  have (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact isMaximalOrder_iff_latticeCubic_eq_map (RingOfIntegers.not_isField F) a.ne_zero b.ne_zero
    (squarefree_discIdeal a b) (fun v ↦ by
      rw [discIdeal_le_asIdeal_iff, isDomain_iff_anisotropic_normForm,
        isRamifiedAt_iff_anisotropic_normForm]) hΛ

end NumberField

section Rat

open Rat.HeightOneSpectrum

variable {a b : ℚˣ}

/-- **The maximality criterion over `ℚ`.** A `ℤ`-order of `ℍ[ℚ,a,b]` is maximal exactly when its
reduced discriminant is generated by the integer discriminant `D` of `ℍ[ℚ,a,b]`, the product of the
primes at which `ℍ[ℚ,a,b]` is ramified. -/
theorem isMaximalOrder_iff_latticeCubic_eq_span_discNat {Λ : Subalgebra ℤ ℍ[ℚ,(a : ℚ),(b : ℚ)]}
    (hΛ : IsOrder ℚ Λ) :
    IsMaximalOrder ℚ Λ ↔
      latticeCubic (Subalgebra.toSubmodule Λ) = span ℤ {(discNat a b : ℚ)} := by
  have (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hsq : Squarefree (Ideal.span {(discNat a b : ℤ)}) :=
    Ideal.squarefree_span_singleton.2 (Int.squarefree_natCast.2 (squarefree_discNat a b))
  rw [isMaximalOrder_iff_latticeCubic_eq_map Int.not_isField a.ne_zero b.ne_zero hsq
    (fun v ↦ ?_) hΛ, Ideal.span, Submodule.map_span, Set.image_singleton]
  · simp
  · rw [v.isDomain_quaternionAlgebra_iff_isRamifiedAtPrime (eq_ratCast _ _) (eq_ratCast _ _),
      ← prime_dvd_discNat_iff, asIdeal_eq_span_natGenerator, Ideal.span_singleton_le_span_singleton]
    exact Int.natCast_dvd_natCast

/-- **The maximality criterion over `ℚ`, by natural numbers.** A `ℤ`-order of `ℍ[ℚ,a,b]` is maximal
exactly when the positive generator of its reduced discriminant is the discriminant `D` of
`ℍ[ℚ,a,b]`. -/
theorem isMaximalOrder_iff_discrdNat_eq {Λ : Subalgebra ℤ ℍ[ℚ,(a : ℚ),(b : ℚ)]}
    (hΛ : IsOrder ℚ Λ) : IsMaximalOrder ℚ Λ ↔ Λ.discrdNat = discNat a b := by
  rw [isMaximalOrder_iff_latticeCubic_eq_span_discNat hΛ, Subalgebra.discrdNat_eq_iff hΛ]

end Rat

end TauCeti.QuaternionAlgebra
