/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import TauCeti.RingTheory.AdicCompletion.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IdealCompletion
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Checks for dyadic completions and localization

For a commutative ring `R`, write `C = lim R ⧸ 2ⁿ` for its dyadic completion. These checks show:

* inverting elements that lie in no dyadic prime, that is in no nonzero prime containing `2`, does
  not change `C`;
* the dyadic completion of `ℤ[1/2]`, and that of `ℚ`, is the zero ring, since `2` is a unit;
* inverting a dyadic element is excluded: `ℤ → ℤ[1/2]` induces no isomorphism of dyadic
  completions, since `ℤ₂` is not the zero ring;
* for a nonzero ideal `I` of a Dedekind domain, two ring maps into the `I`-adic completion agree as
  soon as their components in the complete discrete valuation rings `𝒪_v`, `v ⊇ I`, agree.
-/

public section

open IsDedekindDomain

namespace TauCeti.Examples.AdicCompletionLocalization

/-- Inverting elements outside every dyadic prime does not change the dyadic completion. -/
example {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M : Submonoid R}
    [IsLocalization M S] (h2 : (2 : R) ≠ 0)
    (hM : ∀ v : HeightOneSpectrum R, (2 : R) ∈ v.asIdeal → M ≤ v.asIdeal.primeCompl) :
    Nonempty (AdicCompletion (Ideal.span {(2 : R)}) R ≃ₐ[R]
      AdicCompletion (Ideal.span {(2 : S)}) S) :=
  ⟨AdicCompletion.equivOfIsLocalization (M := M)
    (fun _ hm ↦ (Ideal.Quotient.isUnit_mk_iff_forall_notMem (by simpa using h2)).2 fun v hv ↦
      hM v (hv (Ideal.mem_span_singleton_self 2)) hm)
    (by rw [Ideal.map_span, Set.image_singleton, map_ofNat])⟩

/-- The dyadic completion of `ℤ[1/2]` is the zero ring, not `ℤ[1/2]`. -/
example : Subsingleton (AdicCompletion (Ideal.span {(2 : Localization.Away (2 : ℤ))})
    (Localization.Away (2 : ℤ))) := by
  rw [Ideal.span_singleton_eq_top.2 (by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ))]
  exact IsHausdorff.subsingleton (R := Localization.Away (2 : ℤ)) inferInstance

/-- The dyadic completion of `ℚ` is the zero ring. -/
example : Subsingleton (AdicCompletion (Ideal.span {(2 : ℚ)}) ℚ) := by
  rw [Ideal.span_singleton_eq_top.2 (isUnit_iff_ne_zero.2 two_ne_zero)]
  exact IsHausdorff.subsingleton (R := ℚ) inferInstance

/-- Inverting the dyadic element `2` changes the dyadic completion: `ℤ₂` is not the zero ring,
but the dyadic completion of `ℤ[1/2]` is. -/
example : IsEmpty (AdicCompletion (Ideal.span {(2 : ℤ)}) ℤ ≃+*
    AdicCompletion (Ideal.span {(2 : Localization.Away (2 : ℤ))}) (Localization.Away (2 : ℤ))) := by
  refine ⟨fun e ↦ ?_⟩
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)} ^ 1) := by
    rw [pow_one, Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    decide
  have := (AdicCompletion.surjective_evalₐ (Ideal.span {(2 : ℤ)}) 1).nontrivial
  have : Subsingleton (AdicCompletion (Ideal.span {(2 : Localization.Away (2 : ℤ))})
      (Localization.Away (2 : ℤ))) := by
    rw [Ideal.span_singleton_eq_top.2 (by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ))]
    exact IsHausdorff.subsingleton (R := Localization.Away (2 : ℤ)) inferInstance
  exact not_subsingleton _ e.injective.subsingleton

/-- Two ring maps into the `I`-adic completion of a Dedekind domain agree when all their
components in the rings `𝒪_v`, `v ⊇ I`, agree. -/
example {R K A : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Semiring A] {I : Ideal R} (hI : I ≠ ⊥)
    (f g : A →+* AdicCompletion I R)
    (h : ∀ v a, Ideal.adicCompletionAlgEquivPi K hI (f a) v =
      Ideal.adicCompletionAlgEquivPi K hI (g a) v) :
    f = g :=
  RingHom.ext fun a ↦ (Ideal.adicCompletionAlgEquivPi K hI).injective (funext fun v ↦ h v a)

end TauCeti.Examples.AdicCompletionLocalization
