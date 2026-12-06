/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.RamificationInertia.TamelyRamifiedAlong
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.FiniteEtale.BranchPurity
import TauCeti.AlgebraicGeometry.FiniteEtale.Purity
import TauCeti.RingTheory.Etale.Locus
import TauCeti.RingTheory.IntegralClosure.GoingDown
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.Unramified.Localization

/-!
# Extending finite étale algebras across a regular divisor

Let `R` be a Noetherian ring and `a ∈ R` a nonzerodivisor such that `R ⧸ (a)` is a regular ring,
so that `V(a) ⊆ Spec R` is a regular divisor. Let `S` be a finite `R`-algebra on which `a` is a
nonzerodivisor, whose local rings at the primes containing `a` are normal domains, and which is
étale over `R` away from `a`: `S[1/a]` is formally étale over `R`. For instance `S` is the integral
closure of a regular `R` in a finite étale `R[1/a]`-algebra. Then `S` is étale over `R` if and
only if it is unramified along `a` (`TauCeti.Algebra.IsUnramifiedAlong`): at every prime `Q` of
`S` minimal over `aS` and lying over a prime minimal over `a`, the ramification index is one and
the residue field extension is separable. By
`TauCeti.AlgebraicGeometry.isUnramifiedInCodimOne_spec_iff`, this says that the cover
`Spec S[1/a]` of `D(a)` is unramified over `Spec R` in codimension one, and then `Spec S` is a
finite étale cover of `Spec R` extending it. This is the affine form of Stacks, Lemma 58.31.3
(0EYE).

The forward direction is purity of the branch locus over the regular local rings of `Spec R` along
the divisor. At a prime `p` containing `a`, the local ring `R_p` is regular (Stacks, Lemma
10.106.7 (00NU), `TauCeti.IsRegularLocalRing.localization_of_isRegularRing_quotient`), hence a
normal domain, of positive dimension because `a ∈ p`. The localization `S_p` is finite over
`R_p`, and it is torsion free: it embeds in `S_p[1/a]`, which is étale, hence flat, over `R_p`.
Its maximal ideals lie over the closed point, so contain `a`, and its local rings there are normal
domains. At a prime of `S_p` of height one, either `a` is invertible and `S` is étale there, or
the prime is minimal over `aS` and lies over a prime minimal over `a`, since heights are preserved
by going down along `R_p → S_p`; there `S` is unramified by hypothesis. Purity of the branch locus
(`TauCeti.Algebra.etale_of_isUnramifiedAt_height_eq_one_of_purityHolds`), with purity for the
regular local rings of `R_p` (`TauCeti.IsLocalRing.purityHolds_of_isRegularLocalRing`), makes
`S_p` étale over `R_p`, so `S` is étale over `R` at every prime over `p`.

## Main results

* `TauCeti.Algebra.etale_of_isUnramifiedAlong`: a finite algebra as above, unramified along the
  regular divisor `a`, is étale.
* `TauCeti.Algebra.etale_iff_isUnramifiedAlong`: under the same hypotheses, `S` is étale over `R`
  if and only if it is unramified along `a`.

## References

* [The Stacks Project, Lemma 58.31.3](https://stacks.math.columbia.edu/tag/0EYE), extension of
  finite étale covers across a regular divisor.
* [The Stacks Project, Lemma 58.31.2](https://stacks.math.columbia.edu/tag/0H2W), whose proof
  this follows: extension in codimension one, then purity at the remaining points.
* [The Stacks Project, Lemma 58.21.4](https://stacks.math.columbia.edu/tag/0BMB), purity of the
  branch locus.
-/

public section

open IsLocalRing

universe u

namespace TauCeti.Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {a : R}

/-- An algebra `S` with `S[1/a]` formally étale over `R` is étale at every prime not containing
`a`. -/
private theorem isEtaleAt_of_notMem
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R S a))]
    (Q : Ideal S) [Q.IsPrime] (hQ : algebraMap R S a ∉ Q) : Algebra.IsEtaleAt R Q :=
  Algebra.basicOpen_subset_etaleLocus_iff.mpr ‹_› (show (⟨Q, ‹_›⟩ : PrimeSpectrum S) ∈
    PrimeSpectrum.basicOpen (algebraMap R S a) from hQ)

section Localization

/-! Throughout, `R_p` is the local ring of `R` at a prime `p` and `S_p` the localization of `S` at
the image of `R ∖ p`, a finite `R_p`-algebra. -/

variable (p : Ideal R) [p.IsPrime]

/-- If `a` is a nonzerodivisor on a finite `R`-algebra `S` with `S[1/a]` formally étale over `R`,
then `S_p` is torsion free over `R_p`: it embeds in `S_p[1/a]`, which is étale, hence flat, over
`R_p`. -/
private theorem isTorsionFree_localization [IsNoetherianRing R] [Module.Finite R S]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R S a))]
    (haS : algebraMap R S a ∈ nonZeroDivisors S) :
    Module.IsTorsionFree (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) := by
  let Rp := Localization.AtPrime p
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let f := algebraMap S Sp (algebraMap R S a)
  have : Algebra.FinitePresentation Rp Sp :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale Rp (Localization.Away f) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp fun q hq ↦
      (Algebra.isEtaleAt_localization_iff (S := S) p.primeCompl q.asIdeal).mpr
        (isEtaleAt_of_notMem _ hq)
  have hf : f ∈ nonZeroDivisors Sp :=
    IsLocalization.nonZeroDivisors_le_comap (Algebra.algebraMapSubmonoid S p.primeCompl) Sp haS
  let g := IsScalarTower.toAlgHom Rp Sp (Localization.Away f)
  exact Function.Injective.moduleIsTorsionFree g
    (IsLocalization.injective _ (Submonoid.powers_le.mpr hf)) (map_smul g)

/-- If `S` is integral over `R` and its local rings at the primes containing `a` are normal
domains, then so are the local rings of `S_p` at its maximal ideals, for a prime `p` containing
`a`: these lie over the closed point of `Spec R_p`, so they come from primes of `S` containing
`a`. -/
private theorem isDomain_and_isIntegrallyClosed_localization [Algebra.IsIntegral R S]
    (hS : ∀ (Q : Ideal S) [Q.IsPrime], algebraMap R S a ∈ Q →
      IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
    (hap : a ∈ p) (𝔮 : Ideal (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))
    [𝔮.IsMaximal] :
    IsDomain (Localization.AtPrime 𝔮) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔮) := by
  have : Algebra.IsIntegral (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) :=
    ⟨isIntegral_localization (M := p.primeCompl) (S := S)⟩
  have ha𝔮 : a ∈ (𝔮.under S).under R := by
    rw [Ideal.under_under, ← Ideal.under_under (B := Localization.AtPrime p),
      IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under (Localization.AtPrime p) 𝔮),
      Localization.AtPrime.under_maximalIdeal]
    exact hap
  obtain ⟨_, _⟩ := hS (𝔮.under S) (Ideal.mem_comap.mp ha𝔮)
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Algebra.algebraMapSubmonoid S p.primeCompl) 𝔮
  exact ⟨e.symm.toMulEquiv.isDomain _, .of_equiv e.toRingEquiv⟩

/-- A prime of height one containing a nonzerodivisor `t` is minimal over `t`. -/
private theorem mem_minimalPrimes_of_height_eq_one {T : Type*} [CommRing T] {t : T}
    (ht : t ∈ nonZeroDivisors T) (P : Ideal T) [P.IsPrime] (htP : t ∈ P) (hP : P.height = 1) :
    P ∈ (Ideal.span {t}).minimalPrimes := by
  have : P.FiniteHeight := ⟨Or.inr (by rw [hP]; exact ENat.one_ne_top)⟩
  exact Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).mpr htP)
    (hP.trans_le (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ht))

/-- At a prime `p` containing the regular divisor `a`, an algebra `S` as in
`TauCeti.Algebra.etale_of_isUnramifiedAlong` is unramified along `a`, then `S_p` is unramified
over `R_p` at every prime of height one. If `a` is invertible there, `S` is étale there.
Otherwise the primes below in `S` and in `R` have height one, by going down along `R_p → S_p`, so
they are minimal over `a`, and `S` is unramified there by hypothesis. -/
private theorem isUnramifiedAt_localization [IsNoetherianRing R] [Module.Finite R S]
    [IsRegularLocalRing (Localization.AtPrime p)]
    [Algebra.FormallyEtale R (Localization.Away (algebraMap R S a))]
    (ha : a ∈ nonZeroDivisors R) (haS : algebraMap R S a ∈ nonZeroDivisors S)
    (h : IsUnramifiedAlong R S a)
    (q : Ideal (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))) [q.IsPrime]
    (hq : q.height = 1) : Algebra.IsUnramifiedAt (Localization.AtPrime p) q := by
  rw [Algebra.isUnramifiedAt_localization_iff (S := S) p.primeCompl q]
  by_cases haq : algebraMap R S a ∈ q.under S
  swap
  · have := isEtaleAt_of_notMem _ haq
    infer_instance
  have := isTorsionFree_localization p haS
  have hQ : (q.under S).height = 1 :=
    (IsLocalization.height_under (Algebra.algebraMapSubmonoid S p.primeCompl) q).trans hq
  have hP : ((q.under S).under R).height = 1 := by
    rw [Ideal.under_under, ← Ideal.under_under (B := Localization.AtPrime p),
      IsLocalization.height_under p.primeCompl,
      ← Ideal.height_eq_height_under_of_isIntegral_of_hasGoingDown, hq]
  exact (isUnramifiedAlong_iff_isUnramifiedAt.mp h) _
    (mem_minimalPrimes_of_height_eq_one haS _ haq hQ)
    (mem_minimalPrimes_of_height_eq_one ha _ (Ideal.mem_comap.mpr haq) hP)

end Localization

variable [IsNoetherianRing R] [Module.Finite R S] (ha : a ∈ nonZeroDivisors R)
  [IsRegularRing (R ⧸ Ideal.span {a})] (haS : algebraMap R S a ∈ nonZeroDivisors S)
  (hS : ∀ (Q : Ideal S) [Q.IsPrime], algebraMap R S a ∈ Q →
    IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q))
  [Algebra.FormallyEtale R (Localization.Away (algebraMap R S a))]
include ha haS hS

/-- The local step: at a prime `p` containing `a`, the localization `S_p` of an algebra unramified
along `a` is étale over the regular local ring `R_p`, by purity of the branch locus. -/
private theorem etale_localization (h : IsUnramifiedAlong R S a) (p : Ideal R) [p.IsPrime]
    (hap : a ∈ p) :
    Algebra.Etale (Localization.AtPrime p)
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) := by
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    TauCeti.IsRegularLocalRing.localization_of_isRegularRing_quotient ha p hap
  -- `R_p` has positive dimension, since `p` contains the nonzerodivisor `a`.
  have hdim : 1 ≤ ringKrullDim (Localization.AtPrime p) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p]
    exact WithBot.coe_le_coe.mpr <|
      (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors ha).trans
        (Ideal.height_mono ((Ideal.span_singleton_le_iff_mem _).mpr hap))
  have hRp : ¬IsField (Localization.AtPrime p) :=
    fun h ↦ absurd (ringKrullDim_eq_zero_of_isField h ▸ hdim) (by decide)
  have := isTorsionFree_localization p haS
  -- Purity holds for the regular local rings of `R_p` of dimension at least two.
  have hpurity (𝔮 : Ideal (Localization.AtPrime p)) [𝔮.IsPrime] (h𝔮 : 2 ≤ 𝔮.height) :
      IsLocalRing.PurityHolds (Localization.AtPrime 𝔮) :=
    IsLocalRing.purityHolds_of_isRegularLocalRing <| by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮, ← WithBot.coe_ofNat,
        WithBot.coe_le_coe]
      exact h𝔮
  exact etale_of_isUnramifiedAt_height_eq_one_of_purityHolds hRp hpurity
    (isDomain_and_isIntegrallyClosed_localization p hS hap)
    (fun q _ hq ↦ isUnramifiedAt_localization p ha haS h q hq)

/-- **Extension of finite étale algebras across a regular divisor, affine form.** Let `R` be a
Noetherian ring and `a` a nonzerodivisor of `R` with `R ⧸ (a)` regular. Let `S` be a finite
`R`-algebra on which `a` is a nonzerodivisor, whose local rings at the primes containing `a` are
normal domains, and such that `S[1/a]` is formally étale over `R`. If `S` is unramified along `a`,
then `S` is étale over `R`. -/
@[stacks 0EYE "affine form, for a finite algebra normal along the divisor"]
theorem etale_of_isUnramifiedAlong (h : IsUnramifiedAlong R S a) : Algebra.Etale R S := by
  have : Algebra.FinitePresentation R S :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine Algebra.etaleLocus_eq_univ_iff_etale.mp (Set.eq_univ_of_forall fun ⟨Q, _⟩ ↦ ?_)
  by_cases haQ : algebraMap R S a ∈ Q
  swap
  · exact isEtaleAt_of_notMem Q haQ
  -- At a prime `Q` over `p ∋ a`, use that `S_p` is étale over `R_p`.
  obtain ⟨p, _, hpQ⟩ : ∃ p : Ideal R, p.IsPrime ∧ Q.under R = p :=
    ⟨_, inferInstance, rfl⟩
  let Sp := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have := etale_localization ha haS hS h p (hpQ ▸ haQ)
  have hd : Disjoint (Algebra.algebraMapSubmonoid S p.primeCompl : Set S) Q :=
    ((Ideal.disjoint_map_primeCompl_iff_comap_le (f := algebraMap R S)).mpr hpQ.le).symm
  obtain ⟨q, _, rfl⟩ : ∃ q : Ideal Sp, ∃ _ : q.IsPrime, q.under S = Q :=
    ⟨_, IsLocalization.isPrime_of_isPrime_disjoint _ _ Q ‹_› hd,
      IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hd⟩
  have : Algebra.IsEtaleAt (Localization.AtPrime p) q :=
    Algebra.FormallyEtale.comp _ Sp (Localization.AtPrime q)
  exact (Algebra.isEtaleAt_localization_iff p.primeCompl q).mp this

/-- **Étaleness across a regular divisor.** Let `R` be a Noetherian ring and `a` a nonzerodivisor
of `R` with `R ⧸ (a)` regular. Let `S` be a finite `R`-algebra on which `a` is a nonzerodivisor,
whose local rings at the primes containing `a` are normal domains, and such that `S[1/a]` is
formally étale over `R`. Then `S` is étale over `R` if and only if it is unramified along `a`. -/
@[stacks 0EYE "affine form, for a finite algebra normal along the divisor"]
theorem etale_iff_isUnramifiedAlong : Algebra.Etale R S ↔ IsUnramifiedAlong R S a :=
  ⟨fun _ ↦ isUnramifiedAlong_iff_isUnramifiedAt.mpr fun _ _ _ _ ↦ inferInstance,
    etale_of_isUnramifiedAlong ha haS hS⟩

end TauCeti.Algebra
