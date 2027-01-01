/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.TrivialKernelExtension.Continuous.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import TauCeti.NumberTheory.NumberField.RestrictedRamification.MazurFiniteness
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RepresentationTheory.TrivialKernelExtension.Continuous.Existence
import TauCeti.Topology.Algebra.Ring.Compact

/-!
# Universal continuous extensions for Galois groups with restricted ramification

Let `K` be a number field, `S` a finite set of finite places of `K`, and `L / K` a normal extension,
possibly infinite, which is unramified at the finite places outside `S`, that is, `L ≤ K_S`. By
Hermite's theorem `Gal(L / K)` satisfies Mazur's finiteness condition for every `e ≠ 0`
(`TauCeti.RestrictedRamification.mazurFiniteness_of_le_maxUnramifiedOutside`). So for every subgroup
`H` of `Gal(L / K)` and every continuous representation `M` on a finitely generated module over a
noetherian ring `R`, complete for the `I`-adic topology with `R ⧸ I` finite, the completed relative
homology `H₁(Gal(L / K), H; M)^` is finitely generated, and `M` has a universal continuous extension
with trivial action on the kernel and a section over `H`.

For `R = ℤ_p` with `p` odd this applies to the odd Tate twists `M = ℤ_p(j)`, if `L` contains the
roots of unity of `p`-power order. A complex conjugation acts on `ℤ_p(j)` by `-1`, so there is also
a universal extension of `ℤ_p(j)` among the continuous extensions without a chosen section. Feng,
Galatius and Venkatesh consider such universal extensions for the union of the `p`-Hilbert class
fields of the fields `ℚ(μ_{pⁿ})` and for the maximal extension of `ℚ` unramified outside `p`, with
`j = 2k - 1`.

## Main results

* `TauCeti.RestrictedRamification.finite_completedRelativeBarH1`: finite generation of the completed
  relative homology of `Gal(L / K)`.
* `TauCeti.RestrictedRamification.hasInitial_continuousSectionedExtension`: existence of the
  universal continuous extension with a section over `H`.
* `TauCeti.RestrictedRamification.hasInitial_continuousTrivialKernelExtension_cyclotomic`: existence
  of the universal continuous extension of `ℤ_p(j)`, for `p` and `j` odd.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §§7.4–7.5.
-/

public section

universe u v w

open CategoryTheory IsDedekindDomain Limits NumberField

namespace TauCeti.RestrictedRamification

section General

variable {K : Type v} {Ω : Type w} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {L : IntermediateField K Ω} [Normal K L]
  (hL : L ≤ maxUnramifiedOutside K Ω S) {R : Type u} [CommRing R] {I : Ideal R} [Finite (R ⧸ I)]
  (H : Subgroup Gal(L/K)) {M : Rep.{w} R Gal(L/K)} (hM : finiteAdicRepresentations I M)

include hS hL hM

/-- **Finite generation of the completed relative homology of `Gal(L / K)`**, for a normal extension
`L / K` unramified outside a finite set of finite places. -/
theorem finite_completedRelativeBarH1 [IsPrecomplete I R] (hI : I.FG) :
    Module.Finite R (CompletedRelativeBarH1 I H M) :=
  have : NeZero (Nat.card (R ⧸ I)) := ⟨Nat.card_pos.ne'⟩
  CompletedRelativeBarH1.finite_of_mazurFiniteness hI hM
    (Ideal.Quotient.eq_zero_iff_mem.1 <| by
      rw [map_natCast, ← nsmul_one, card_nsmul_eq_zero'])
    (mazurFiniteness_of_le_maxUnramifiedOutside (Nat.card (R ⧸ I)) hS hL)

/-- **The universal continuous extension for `Gal(L / K)`**: if `L / K` is a normal extension
unramified outside a finite set of finite places, every continuous representation of `Gal(L / K)` on
a finitely generated module has a universal continuous extension with trivial action on the kernel
and a section over `H`. -/
theorem hasInitial_continuousSectionedExtension [IsNoetherianRing R] [IsAdicComplete I R] :
    HasInitial (ContinuousSectionedExtension I H M) :=
  (ContinuousSectionedExtension.hasInitial_iff_finite_completedRelativeBarH1 hM).2 <|
    finite_completedRelativeBarH1 hS hL H hM I.fg_of_isNoetherianRing

end General

section Cyclotomic

/-- The Tate twist `ℤ_p(j)`, that is, `ℤ_p` with `Gal(L / K)` acting by the `j`-th power of the
cyclotomic character of `L`, is a continuous representation for the `p`-adic topology. -/
theorem finiteAdicRepresentations_cyclotomicCharacter_zpow (K L : Type*) [Field K] [Field L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] (j : ℤ) :
    finiteAdicRepresentations (Ideal.span {(p : ℤ_[p])}) (Rep.of (Representation.ofLinearCharacter
      (((cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L)) ^ j))) :=
  finiteAdicRepresentations_ofLinearCharacter
    (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ IsLocalRing.isAdic_maximalIdeal ℤ_[p])
    (Units.continuous_val.comp ((cyclotomicCharacter.continuous p K L).zpow j))

variable {K : Type v} {Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) {L : IntermediateField K Ω} [Normal K L]
  (hL : L ≤ maxUnramifiedOutside K Ω S) {p : ℕ} [Fact p.Prime]

include hS hL

/-- **The universal continuous extension of an odd Tate twist.** Let `p` be an odd prime and `L / K`
a normal extension unramified outside a finite set of finite places, such that `L` contains the
roots of unity of `p`-power order and `Gal(L / K)` contains the complex conjugation of an embedding
`L → ℂ`. For odd `j`, the representation `ℤ_p(j)` of `Gal(L / K)` has a universal extension among
the continuous extensions with trivial action on the kernel. -/
theorem hasInitial_continuousTrivialKernelExtension_cyclotomic
    [∀ i, HasEnoughRootsOfUnity L (p ^ i)] (hp : p ≠ 2) {φ : L →+* ℂ} {c : Gal(L/K)}
    (hc : ComplexEmbedding.IsConj φ c) {j : ℤ} (hj : Odd j) :
    HasInitial (ContinuousTrivialKernelExtension (Ideal.span {(p : ℤ_[p])})
      (Rep.of (Representation.ofLinearCharacter
        (((cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L)) ^ j)))) := by
  have : NeZero (p : ℤ_[p]) := ⟨mod_cast (Fact.out : p.Prime).ne_zero⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := PadicInt.finite_quotient_span NeZero.out
  refine ContinuousTrivialKernelExtension.hasInitial_of_mazurFiniteness (c := c) (r := -1)
    (finiteAdicRepresentations_cyclotomicCharacter_zpow K L p j) (fun m ↦ ?_) ?_
    (Ideal.mem_span_singleton_self _) (mazurFiniteness_of_le_maxUnramifiedOutside p hS hL)
  · have h : (cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/K) L) c = -1 :=
      cyclotomicCharacter_eq_neg_one_of_isConj p hc
    refine (Representation.ofLinearCharacter_apply _ c m).trans ?_
    rw [pow_apply, h, hj.neg_one_zpow]
    simp
  · rw [← neg_add', one_add_one_eq_two]
    exact (PadicInt.isUnit_two hp).neg

end Cyclotomic

end TauCeti.RestrictedRamification
