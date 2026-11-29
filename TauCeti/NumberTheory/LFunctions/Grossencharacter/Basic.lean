/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Algebraic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Presentations of algebraic Hecke characters

An algebraic Hecke character of a number field `K` (Weil's type `A₀`) is an idele class character
`χ` whose archimedean restriction agrees on the identity component with the character
`x ↦ ∏_τ τ(x) ^ n_τ` of integer exponents `n_τ`, one for each embedding `τ : K →+* ℂ`. Its
L-function is a Dirichlet series over the ideals, and Hecke's theta-series proof of its
functional equation works with the ideal-theoretic shadow of `χ`: the values of its unitary
part at the prime ideals, the exponents `n_τ`, and a modulus outside of which `χ` is unramified.

A `TauCeti.LFunctions.Grossencharacter K 𝔪` records all of these at a modulus `𝔪`, with the idele
class character as the primary object and every other field pinned to it:

* `unitaryWeight` is the completely multiplicative ideal weight of the unitary part `χ_u`: at a
  prime `𝔭 ∤ 𝔪` it is the local component of `χ_u` at any uniformizer of `K_𝔭`, and it vanishes
  at the ideals not prime to `𝔪`;
* `infinityType` is the algebraic infinity type `n`, agreeing with the archimedean restriction of
  `χ` on the identity component, and on the nose at the real places outside `𝔪`;
* `χ` is trivial on the ideles of `ideleCongruenceSubgroup 𝔪` with all archimedean coordinates
  `1`. Triviality on the whole congruence subgroup, which contains the archimedean identity
  components, would force finite order.

A presentation is therefore determined by its Hecke character (`Grossencharacter.ext`). Every
finite-order character of a ray class group is presented (`Grossencharacter.ofRayClassCharacter`),
with the ray-class weight, the zero infinity type, and the presented L-function of the ray class
character (`Grossencharacter.lFunctionC_ofRayClassCharacter`).

The real shift is not a field. On ideals the convention is `χ = χ_u N^σ`: at a uniformizer `π_𝔭`
of a prime `𝔭 ∤ 𝔪`, `χ(π_𝔭) = χ_u(𝔭) N𝔭 ^ σ` (`Grossencharacter.toHeckeCharacter_primeIdele`).
Since `‖π_𝔭‖ = N𝔭⁻¹`, this ideal-side shift `σ = Grossencharacter.idealShift` is the negative of
the idelic shift `HeckeCharacter.shift`, which is defined by `|χ| = ‖·‖ ^ shift`. The presented
L-function `Grossencharacter.lFunctionC` is the canonical meromorphic continuation of
`∑_𝔞 χ_u(𝔞) N𝔞 ^ (σ - s)` from its half-plane of absolute convergence `Re s > 1 + σ`.

## Main definitions

* `TauCeti.LFunctions.Grossencharacter`: a presentation of an algebraic Hecke character at a
  modulus.
* `TauCeti.LFunctions.Grossencharacter.idealShift`: the ideal-side shift.
* `TauCeti.LFunctions.Grossencharacter.ofRayClassCharacter`: the presentation of a ray class
  character.
* `TauCeti.LFunctions.Grossencharacter.lFunctionC`: the presented L-function.

## Main results

* `TauCeti.LFunctions.Grossencharacter.ext`: a presentation is determined by its Hecke character.
* `TauCeti.LFunctions.Grossencharacter.infiniteComponent_eq_of_infinityType_eq_of_isComplex`:
  presentations with equal algebraic infinity types agree at every complex place.
* `TauCeti.LFunctions.Grossencharacter.infiniteComponent_apply_eq_of_infinityType_eq_of_isReal`:
  presentations with equal algebraic infinity types agree at a real place on positive or
  parity-compatible inputs.
* `TauCeti.LFunctions.Grossencharacter.eqOn_raySubgroup_of_infinityType_eq`,
  `TauCeti.LFunctions.Grossencharacter.ext_of_infinityType_eq`: presentations with the same
  algebraic infinity type agree on `raySubgroup 𝔪`, and hence everywhere when
  `raySubgroup 𝔪 = ⊤`.
* `TauCeti.LFunctions.Grossencharacter.badPrimes_unitaryWeight`: the bad primes of the unitary
  weight of a presentation are the primes in the support of `𝔪`.
* `TauCeti.LFunctions.Grossencharacter.isGood_unitaryWeight_iff`,
  `TauCeti.LFunctions.Grossencharacter.isGood_unitaryWeight_iff_of_finitePart_eq_top`,
  `TauCeti.LFunctions.Grossencharacter.isGood_unitaryWeight_modulus_one_iff`: an ideal is good for
  the unitary weight of a presentation iff it is coprime to the modulus (and iff nonzero when the
  finite part is trivial).
* `TauCeti.LFunctions.Grossencharacter.unitaryWeight_eq_mul`: multiplying underlying Hecke
  characters at the same modulus multiplies their unitary ideal weights.
* `TauCeti.LFunctions.Grossencharacter.isAlgebraic`: the presented Hecke character is algebraic.
* `TauCeti.LFunctions.Grossencharacter.conductorExponent_le_exponent`,
  `TauCeti.LFunctions.Grossencharacter.finiteConductor_dvd_finitePart`,
  `TauCeti.LFunctions.Grossencharacter.finiteConductor_eq_top_of_finitePart_eq_top`,
  `TauCeti.LFunctions.Grossencharacter.mk_finiteConductor_dvd_mk_finitePart` and
  `TauCeti.LFunctions.Grossencharacter.mk_finiteConductor_dvd`: the finite conductor of the
  presented character divides the finite part of the modulus.
* `TauCeti.LFunctions.Grossencharacter.toHeckeCharacter_primeIdele`: the value at a prime idele.
* `TauCeti.LFunctions.Grossencharacter.idealShift_eq_neg_half_add_infinityType`: the ideal-side
  shift equals minus half the sum of the two conjugate algebraic exponents at any complex place.
* `TauCeti.LFunctions.Grossencharacter.infinityType_unitaryPart`: the infinity type of the unitary
  part has vanishing real and complex modulus exponents.
* `TauCeti.LFunctions.Grossencharacter.lFunctionC_ofRayClassCharacter`: the presented L-function
  of a ray class character is its Hecke L-function.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6 and §8.
* A. Weil, *Basic Number Theory*, Chapter VII, §3.
-/

public section
noncomputable section

open Set IsDedekindDomain NumberField
open scoped NumberField NNReal

namespace TauCeti.LFunctions

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **A presentation of an algebraic Hecke character at a modulus `𝔪`.** The idele class character
`toHeckeCharacter` is the primary object, and every other field is pinned to it, so that a
presentation is determined by its Hecke character (`Grossencharacter.ext`).

* `unitaryWeight` is the ideal weight of the unitary part: at a prime `v ∤ 𝔪` it is the local
  component of `toHeckeCharacter.unitaryPart` at any uniformizer of `K_v`, and it vanishes at the
  ideals not prime to `𝔪`.
* `infinityType` is the algebraic infinity type of the archimedean restriction: they agree on the
  identity component, which witnesses that `toHeckeCharacter` is algebraic, and their parities
  agree at the real places outside `𝔪`.
* `𝔪` is a modulus of definition: `toHeckeCharacter` is trivial on the ideles of
  `ideleCongruenceSubgroup 𝔪` whose archimedean coordinates are all `1`. -/
structure Grossencharacter (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) where
  /-- The presented idele class character. -/
  toHeckeCharacter : HeckeCharacter K
  /-- The ideal weight of the unitary part, extended by zero at the ideals not prime to `𝔪`. -/
  unitaryWeight : UnitaryIdealWeight K
  /-- The integer exponents of the archimedean restriction, one at each complex embedding. -/
  infinityType : AlgebraicInfinityType K
  /-- The character is trivial on the finite part of the congruence subgroup of `𝔪`. -/
  eq_one_of_mem : ∀ y ∈ ideleCongruenceSubgroup 𝔪,
    (∀ w : InfinitePlace K, w.ideleInfiniteCoord y = 1) →
      toHeckeCharacter (y : IdeleClassGroup (𝓞 K) K) = 1
  /-- The archimedean restriction agrees with `infinityType` on the identity component. -/
  agreesOnIdentityComponent : toHeckeCharacter.infinityType.AgreesOnIdentityComponent
    (AlgebraicInfinityType.toContinuous infinityType)
  /-- At the real places outside `𝔪`, no sign twist is presented. -/
  realParity_eq : ∀ w, w ∉ 𝔪.infinitePart →
    toHeckeCharacter.infinityType.realParity w =
      (AlgebraicInfinityType.toContinuous infinityType).realParity w
  /-- The weight vanishes at the ideals not prime to `𝔪`. -/
  unitaryWeight_eq_zero : ∀ I : Ideal (𝓞 K), ¬ 𝔪.IsCoprimeTo I → unitaryWeight.val I = 0
  /-- At a prime `v ∤ 𝔪`, the weight is the local component of the unitary part at a
  uniformizer. -/
  unitaryWeight_apply : ∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ 𝔪.finitePart →
    ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = WithZero.exp (-1) →
      unitaryWeight.val v.asIdeal = toHeckeCharacter.unitaryPart.finiteComponent v u

namespace Grossencharacter

variable {𝔪 : Modulus K}

/-- **The presented Hecke character is algebraic**, of Weil's type `A₀`, with algebraic infinity
type `infinityType`. -/
theorem isAlgebraic (χ : Grossencharacter K 𝔪) : χ.toHeckeCharacter.IsAlgebraic :=
  HeckeCharacter.isAlgebraic_iff_exists_agreesOnIdentityComponent.mpr
    ⟨χ.infinityType, χ.agreesOnIdentityComponent⟩

/-- Because `χ` is algebraic, the infinity type of `χ.toHeckeCharacter.unitaryPart` has vanishing
real and complex modulus exponents at every archimedean place, retaining only the real parities and
complex angular frequencies of `χ`. -/
theorem infinityType_unitaryPart (χ : Grossencharacter K 𝔪) :
    χ.toHeckeCharacter.unitaryPart.infinityType =
      { realExponent := 0
        realParity := χ.toHeckeCharacter.infinityType.realParity
        complexExponent := 0
        complexAngularFrequency :=
          (AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency } := by
  obtain ⟨hre_eq, hce_eq, hfreq_eq⟩ :=
    (χ.toHeckeCharacter.infinityType.agreesOnIdentityComponent_iff _).mp
      χ.agreesOnIdentityComponent
  rw [HeckeCharacter.unitaryPart_def, HeckeCharacter.infinityType_mul,
    HeckeCharacter.infinityType_normPow]
  ext w
  · exact Complex.ext (by simp) (by simp [hre_eq])
  · simp
  · exact Complex.ext (by simp) (by simp [hce_eq])
  · simp [hfreq_eq]

/-- The weight of a presentation vanishes at the primes dividing the modulus. -/
theorem unitaryWeight_apply_of_dvd (χ : Grossencharacter K 𝔪) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) : χ.unitaryWeight.val v.asIdeal = 0 :=
  χ.unitaryWeight_eq_zero _ fun h ↦
    (Modulus.isCoprimeTo_iff.mp h).2 v ((𝔪.mem_support_iff v).mpr hv) dvd_rfl

/-- **The bad primes of the unitary weight of a presentation are the primes dividing the
modulus**: at a prime `v ∣ 𝔪` the weight vanishes, and at every prime `v ∤ 𝔪` it is a local
component of the unitary part at a uniformizer and hence nonzero. -/
theorem badPrimes_unitaryWeight (χ : Grossencharacter K 𝔪) :
    χ.unitaryWeight.val.badPrimes = (𝔪.support : Set (HeightOneSpectrum (𝓞 K))) := by
  ext v
  rw [MultiplicativeIdealWeight.mem_badPrimes, SetLike.mem_coe, 𝔪.mem_support_iff v]
  refine ⟨fun h0 ↦ ?_, fun hv ↦ χ.unitaryWeight_apply_of_dvd hv⟩
  by_contra hv
  obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
  rw [χ.unitaryWeight_apply v hv u hu] at h0
  exact Units.ne_zero _ h0

/-- An ideal is good for the unitary weight of a presentation at `𝔪` if and only if it is coprime
to `𝔪`. -/
theorem isGood_unitaryWeight_iff (χ : Grossencharacter K 𝔪) (I : Ideal (𝓞 K)) :
    χ.unitaryWeight.val.IsGood I ↔ 𝔪.IsCoprimeTo I := by
  simp only [MultiplicativeIdealWeight.IsGood, χ.badPrimes_unitaryWeight, Ideal.isPrimeTo_iff,
    Modulus.isCoprimeTo_iff, Finset.mem_coe]

/-- An ideal is good for the unitary weight of a presentation at a modulus with trivial finite part
if and only if the ideal is nonzero. -/
theorem isGood_unitaryWeight_iff_of_finitePart_eq_top (χ : Grossencharacter K 𝔪)
    (h : 𝔪.finitePart = ⊤) (I : Ideal (𝓞 K)) :
    χ.unitaryWeight.val.IsGood I ↔ I ≠ ⊥ := by
  simp [χ.isGood_unitaryWeight_iff, Modulus.isCoprimeTo_iff,
    Modulus.support_eq_empty_of_finitePart_eq_top h]

/-- For a presentation at `Modulus.one K`, an ideal is good for the unitary weight if and only if
it is nonzero. -/
@[simp]
theorem isGood_unitaryWeight_modulus_one_iff (χ : Grossencharacter K (Modulus.one K))
    (I : Ideal (𝓞 K)) :
    χ.unitaryWeight.val.IsGood I ↔ I ≠ ⊥ :=
  χ.isGood_unitaryWeight_iff_of_finitePart_eq_top Modulus.one_finitePart I

/-- Two presentations of the same Hecke character, even at different moduli, have the same
algebraic infinity type. -/
theorem infinityType_congr {𝔫 : Modulus K} {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) : χ.infinityType = ψ.infinityType :=
  AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
    (χ.agreesOnIdentityComponent.symm.trans (h ▸ ψ.agreesOnIdentityComponent))

/-- A presentation of a finite-order Hecke character has the zero algebraic infinity type. -/
theorem infinityType_eq_zero_of_isFiniteOrder (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.IsFiniteOrder) : χ.infinityType = 0 := by
  obtain ⟨ε, hε⟩ := HeckeCharacter.exists_finiteOrderInfinityType h
  have hagrees : χ.toHeckeCharacter.infinityType.AgreesOnIdentityComponent
      (AlgebraicInfinityType.toContinuous 0) := by
    rw [hε, map_zero,
      ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
    exact ⟨ε, (zero_add _).symm⟩
  exact AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
    (χ.agreesOnIdentityComponent.symm.trans hagrees)

/-- If the underlying Hecke character of a presentation `ξ` at `𝔪` is the product of those of
presentations `χ` and `ψ` at the same modulus `𝔪`, then `ξ.unitaryWeight = χ.unitaryWeight *
ψ.unitaryWeight`. -/
theorem unitaryWeight_eq_mul {ξ χ ψ : Grossencharacter K 𝔪}
    (h : ξ.toHeckeCharacter = χ.toHeckeCharacter * ψ.toHeckeCharacter) :
    ξ.unitaryWeight = χ.unitaryWeight * ψ.unitaryWeight := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v.asIdeal ∣ 𝔪.finitePart
  · simp [ξ.unitaryWeight_apply_of_dvd hv, χ.unitaryWeight_apply_of_dvd hv,
      ψ.unitaryWeight_apply_of_dvd hv]
  · obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    simp [ξ.unitaryWeight_apply v hv u hu, χ.unitaryWeight_apply v hv u hu,
      ψ.unitaryWeight_apply v hv u hu, h]

/-- **A presentation is determined by its Hecke character.** The infinity type is determined on
the identity component (`AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff`), and
the weight is determined at every prime: at the primes of `𝔪` it vanishes, and at the others it is
a local component of the unitary part. -/
@[ext]
theorem ext {χ ψ : Grossencharacter K 𝔪} (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ = ψ := by
  have hn : χ.infinityType = ψ.infinityType := infinityType_congr h
  have hw : χ.unitaryWeight = ψ.unitaryWeight := by
    refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    by_cases hv : v.asIdeal ∣ 𝔪.finitePart
    · rw [χ.unitaryWeight_apply_of_dvd hv, ψ.unitaryWeight_apply_of_dvd hv]
    · obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
      rw [χ.unitaryWeight_apply v hv u hu, ψ.unitaryWeight_apply v hv u hu, h]
  cases χ
  cases ψ
  simp_all

/-- The presentations at `𝔪` embed into the Hecke characters. -/
theorem toHeckeCharacter_injective :
    Function.Injective (toHeckeCharacter : Grossencharacter K 𝔪 → HeckeCharacter K) :=
  fun _ _ ↦ ext

private theorem agreesOnIdentityComponent_of_infinityType_eq {𝔪 𝔫 : Modulus K}
    {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.infinityType = ψ.infinityType) :
    χ.toHeckeCharacter.infinityType.AgreesOnIdentityComponent ψ.toHeckeCharacter.infinityType :=
  χ.agreesOnIdentityComponent.trans (h ▸ ψ.agreesOnIdentityComponent.symm)

/-- Two presentations with the same algebraic infinity type have the same archimedean component at
every complex place: their continuous infinity types agree on the identity component, which
determines the complex components completely. -/
theorem infiniteComponent_eq_of_infinityType_eq_of_isComplex {𝔪 𝔫 : Modulus K}
    {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.infinityType = ψ.infinityType) {w : InfinitePlace K} (hw : w.IsComplex) :
    χ.toHeckeCharacter.infiniteComponent w = ψ.toHeckeCharacter.infiniteComponent w := by
  obtain ⟨_, hce, hkf⟩ :=
    (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
      (agreesOnIdentityComponent_of_infinityType_eq h)
  have hc : χ.toHeckeCharacter.complexComponent ⟨w, hw⟩ =
      ψ.toHeckeCharacter.complexComponent ⟨w, hw⟩ := by
    rw [HeckeCharacter.complexComponent_eq, HeckeCharacter.complexComponent_eq,
      congrFun hce ⟨w, hw⟩, congrFun hkf ⟨w, hw⟩]
  let e := Units.mapContinuousMulEquiv
    (NumberField.InfinitePlace.Completion.continuousMulEquivComplexOfIsComplex hw)
  refine ContinuousMonoidHom.ext fun u ↦ ?_
  have hu := DFunLike.congr_fun hc (e u)
  rwa [HeckeCharacter.complexComponent_apply, HeckeCharacter.complexComponent_apply,
    e.symm_apply_apply] at hu

/-- Two presentations with the same algebraic infinity type have equal archimedean components at a
real place `w` on any unit `u` whose real coordinate is positive or at a place where both
presentations have the same real parity. -/
theorem infiniteComponent_apply_eq_of_infinityType_eq_of_isReal {𝔪 𝔫 : Modulus K}
    {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.infinityType = ψ.infinityType) {w : InfinitePlace K} (hw : w.IsReal)
    (u : w.Completionˣ)
    (hu : 0 < NumberField.InfinitePlace.Completion.continuousMulEquivRealOfIsReal hw
          (u : w.Completion) ∨
      χ.toHeckeCharacter.infinityType.realParity ⟨w, hw⟩ =
        ψ.toHeckeCharacter.infinityType.realParity ⟨w, hw⟩) :
    χ.toHeckeCharacter.infiniteComponent w u = ψ.toHeckeCharacter.infiniteComponent w u := by
  obtain ⟨hre, -, -⟩ :=
    (ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
      (agreesOnIdentityComponent_of_infinityType_eq h)
  set w' : {w : InfinitePlace K // w.IsReal} := ⟨w, hw⟩
  let r : ℝˣ := Units.mapContinuousMulEquiv
    (NumberField.InfinitePlace.Completion.continuousMulEquivRealOfIsReal hw) u
  have hcomp (ξ : HeckeCharacter K) :
      ((ξ.infiniteComponent w u : ℂˣ) : ℂ) = (ξ.realComponent w' r : ℂ) := by
    rw [HeckeCharacter.realComponent_apply, ContinuousMulEquiv.symm_apply_apply]
  apply Units.ext
  rw [hcomp χ.toHeckeCharacter, hcomp ψ.toHeckeCharacter,
    HeckeCharacter.realComponent_eq, HeckeCharacter.realComponent_eq, congrFun hre w']
  rcases hu with hpos | hpar
  · have hrpos : 0 < (r : ℝ) := by
      simpa only [r, Units.coe_mapContinuousMulEquiv_apply,
        InfinitePlace.Completion.continuousMulEquivRealOfIsReal_apply] using hpos
    rw [coe_realUnitsCharacter_apply, coe_realUnitsCharacter_apply, sign_pos hrpos]
    simp
  · rw [hpar]

/-- **Agreement on the ray subgroup from equality of infinity types**: two presentations at the
same modulus `𝔪` with the same algebraic infinity type have underlying Hecke characters that agree
on `raySubgroup 𝔪`. -/
theorem eqOn_raySubgroup_of_infinityType_eq {𝔪 : Modulus K} {χ ψ : Grossencharacter K 𝔪}
    (h : χ.infinityType = ψ.infinityType) :
    Set.EqOn χ.toHeckeCharacter ψ.toHeckeCharacter
      (raySubgroup 𝔪 : Set (IdeleClassGroup (𝓞 K) K)) := by
  intro c hc
  obtain ⟨y, hy, rfl⟩ := mem_raySubgroup_iff.mp hc
  have hfin_mem := ideleCongruenceSubgroup.ofFiniteIdele_toFiniteIdele_mem hy
  have hfin_inf (w : InfinitePlace K) :
      w.ideleInfiniteCoord
        (IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K y)) = 1 :=
    InfinitePlace.ideleInfiniteCoord_ofFiniteIdele w _
  apply Units.ext
  rw [QuotientGroup.mk'_apply, ← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele y]
  simp only [QuotientGroup.mk_mul, map_mul, χ.eq_one_of_mem _ hfin_mem hfin_inf,
    ψ.eq_one_of_mem _ hfin_mem hfin_inf, mul_one, QuotientGroup.mk_prod, map_prod, Units.coe_prod]
  -- Compare the archimedean coordinates place by place via the real and complex companions.
  refine Finset.prod_congr rfl fun w _ ↦ congrArg Units.val ?_
  rw [← IdeleClassGroup.ofCompletion_apply, ← HeckeCharacter.infiniteComponent_apply,
    ← HeckeCharacter.infiniteComponent_apply]
  rcases w.isReal_or_isComplex with hw | hw
  · refine infiniteComponent_apply_eq_of_infinityType_eq_of_isReal h hw (w.ideleInfiniteCoord y) ?_
    by_cases hw_mem : ⟨w, hw⟩ ∈ 𝔪.infinitePart
    · exact .inl (by
        simpa [InfinitePlace.Completion.continuousMulEquivRealOfIsReal_apply] using
          ideleCongruenceSubgroup.extensionEmbeddingOfIsReal_pos hy hw_mem)
    · exact .inr (by rw [χ.realParity_eq ⟨w, hw⟩ hw_mem, ψ.realParity_eq ⟨w, hw⟩ hw_mem, h])
  · exact DFunLike.congr_fun
      (infiniteComponent_eq_of_infinityType_eq_of_isComplex h hw) (w.ideleInfiniteCoord y)

/-- **Uniqueness by infinity type when `raySubgroup 𝔪 = ⊤`**: if every idele class lies in
`raySubgroup 𝔪` (in particular, at `Modulus.one K` when `K` has class number `1`), then two
presentations at `𝔪` with the same algebraic infinity type are equal. -/
theorem ext_of_infinityType_eq {𝔪 : Modulus K} (hray : raySubgroup 𝔪 = ⊤)
    {χ ψ : Grossencharacter K 𝔪} (h : χ.infinityType = ψ.infinityType) : χ = ψ :=
  ext (ContinuousMonoidHom.ext fun c ↦
    eqOn_raySubgroup_of_infinityType_eq h (hray ▸ Subgroup.mem_top c))

/-! ### The finite conductor of a presentation -/

/-- **The conductor exponents of a presentation are bounded by its modulus**: at every finite
place `v`, the conductor exponent of the presented character is at most the exponent of `v` in
`𝔪`, that is, the character is trivial on `U(K_v, 𝔪.exponent v)`. -/
theorem conductorExponent_le_exponent (χ : Grossencharacter K 𝔪)
    (v : HeightOneSpectrum (𝓞 K)) :
    χ.toHeckeCharacter.conductorExponent v ≤ 𝔪.exponent v :=
  (χ.toHeckeCharacter.conductorExponent_le_iff v _).mpr fun u hu ↦ by
    rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
    exact χ.eq_one_of_mem _ (ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr hu)
      fun w ↦ InfinitePlace.ideleInfiniteCoord_ofAdicCompletion w v u

/-- **The finite conductor of a presentation divides the finite part of its modulus.** -/
theorem finiteConductor_dvd_finitePart (χ : Grossencharacter K 𝔪) :
    χ.toHeckeCharacter.finiteConductor ∣ 𝔪.finitePart := by
  rw [Ideal.dvd_iff_le]
  refine (le_iInf fun v ↦ ?_).trans
    (Ideal.iInf_maxPowDividing_eq χ.toHeckeCharacter.finiteConductor_ne_bot).le
  -- `maxPowDividing` is the prime power recorded by the conductor exponent.
  rw [HeightOneSpectrum.maxPowDividing, χ.toHeckeCharacter.count_finiteConductor]
  exact (Ideal.dvd_iff_le.mp (𝔪.pow_exponent_dvd_finitePart v)).trans
    (Ideal.pow_le_pow_right (χ.conductorExponent_le_exponent v))

/-- If the finite part of the modulus of a presentation is `⊤`, then its presented Hecke
character has finite conductor `⊤` (it is everywhere unramified at finite places). -/
theorem finiteConductor_eq_top_of_finitePart_eq_top (χ : Grossencharacter K 𝔪)
    (h : 𝔪.finitePart = ⊤) : χ.toHeckeCharacter.finiteConductor = ⊤ := by
  have hdvd := χ.finiteConductor_dvd_finitePart
  rwa [h, Ideal.dvd_iff_le, top_le_iff] at hdvd

/-- **The finite conductor of a presentation, as a modulus without real places, divides the
finite part of its modulus**, also taken without real places. -/
theorem mk_finiteConductor_dvd_mk_finitePart (χ : Grossencharacter K 𝔪) :
    (⟨χ.toHeckeCharacter.finiteConductor, χ.toHeckeCharacter.finiteConductor_ne_bot, ∅⟩ :
      Modulus K) ∣ ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, ∅⟩ :=
  Modulus.dvd_iff.mpr ⟨χ.finiteConductor_dvd_finitePart, Finset.Subset.refl _⟩

/-- **The finite conductor of a presentation, as a modulus without real places, divides the
modulus of the presentation.** -/
theorem mk_finiteConductor_dvd (χ : Grossencharacter K 𝔪) :
    (⟨χ.toHeckeCharacter.finiteConductor, χ.toHeckeCharacter.finiteConductor_ne_bot, ∅⟩ :
      Modulus K) ∣ 𝔪 :=
  Modulus.dvd_trans χ.mk_finiteConductor_dvd_mk_finitePart
    (Modulus.dvd_iff.mpr ⟨dvd_rfl, Finset.empty_subset _⟩)

/-! ### The shift -/

/-- **The ideal-side shift** `σ` of the convention `χ = χ_u N ^ σ` on ideals
(`toHeckeCharacter_primeIdele`). It is the **negative** of the idelic shift
`HeckeCharacter.shift`, defined by `|χ| = ‖·‖ ^ shift`, because a uniformizer at `𝔭` has idele
norm `N𝔭⁻¹`. -/
def idealShift (χ : Grossencharacter K 𝔪) : ℝ :=
  -χ.toHeckeCharacter.shift

/-- The defining equation of the ideal-side shift. -/
theorem idealShift_def (χ : Grossencharacter K 𝔪) :
    χ.idealShift = -χ.toHeckeCharacter.shift :=
  (rfl)

/-- Two presentations of the same Hecke character have the same ideal-side shift. -/
theorem idealShift_congr {𝔫 : Modulus K} {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) : χ.idealShift = ψ.idealShift := by
  rw [idealShift_def, idealShift_def, h]

/-- A presentation of a finite-order Hecke character has ideal-side shift `0`. -/
theorem idealShift_eq_zero_of_isFiniteOrder (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.IsFiniteOrder) : χ.idealShift = 0 := by
  rw [idealShift_def, HeckeCharacter.shift_eq_zero_of_isOfFinOrder h, neg_zero]

/-- At any complex place `w` of `K`, the ideal-side shift of a presentation `χ` equals
`-((χ.infinityType w.val.embedding + χ.infinityType (conj w.val.embedding)) / 2)`. -/
theorem idealShift_eq_neg_half_add_infinityType (χ : Grossencharacter K 𝔪)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    χ.idealShift =
      -(((χ.infinityType w.val.embedding +
        χ.infinityType (ComplexEmbedding.conjugate w.val.embedding) : ℤ) : ℝ) / 2) := by
  have hce := ((ContinuousInfinityType.agreesOnIdentityComponent_iff _ _).mp
    χ.agreesOnIdentityComponent).2.1
  have hre := congrArg Complex.re (congrFun hce w)
  rw [HeckeCharacter.re_complexExponent_infinityType,
    AlgebraicInfinityType.toContinuous_complexExponent, ← Int.cast_add, Complex.intCast_re] at hre
  rw [idealShift_def]
  linarith

/-- **The value at a prime idele.** At a uniformizer `π_v` of `K_v`, `v ∤ 𝔪`, the presented Hecke
character is the unitary weight times the norm to the ideal-side shift:
`χ(π_v) = χ_u(v) N(v) ^ idealShift`. -/
theorem toHeckeCharacter_primeIdele (χ : Grossencharacter K 𝔪) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ 𝔪.finitePart) (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    ((χ.toHeckeCharacter.finiteComponent v u : ℂˣ) : ℂ) =
      χ.unitaryWeight.val v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (χ.idealShift : ℂ) := by
  -- Split `χ = χ_u ‖·‖ ^ shift`; a uniformizer idele has norm `N(v)⁻¹`.
  rw [← χ.toHeckeCharacter.unitaryPart_mul_normPow_shift, HeckeCharacter.finiteComponent_mul,
    ContinuousMonoidHom.mul_apply, Units.val_mul, ← χ.unitaryWeight_apply v hv u hu]
  -- `N(v)` is a natural number, so its argument is `0 ≠ π` and `(N(v)⁻¹) ^ s = N(v) ^ (-s)`.
  have harg : (v.asIdeal.absNorm : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  simp [IdeleClassGroup.ofAdicCompletion_apply,
    coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu, idealShift_def,
    Complex.inv_cpow _ _ harg, Complex.cpow_neg]

/-! ### The presentation of a ray class character -/

/-- **The presentation of a ray class character** `η` of `𝔪`: the Hecke character
`HeckeCharacter.ofRayClassCharacter 𝔪 η`, the ray-class weight `η.toUnitaryIdealWeight` and the
zero infinity type. -/
def ofRayClassCharacter (η : RayClassCharacter 𝔪) : Grossencharacter K 𝔪 where
  toHeckeCharacter := HeckeCharacter.ofRayClassCharacter 𝔪 η
  unitaryWeight := η.toUnitaryIdealWeight
  infinityType := 0
  eq_one_of_mem y hy _ := HeckeCharacter.ofRayClassCharacter_apply_eq_one_of_mem_raySubgroup η
    (mem_raySubgroup_iff.mpr ⟨y, hy, rfl⟩)
  agreesOnIdentityComponent := by
    obtain ⟨ε, hε⟩ := HeckeCharacter.exists_finiteOrderInfinityType
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)
    rw [hε, map_zero,
      ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
    exact ⟨ε, (zero_add _).symm⟩
  realParity_eq w hw := by
    rw [map_zero, ContinuousInfinityType.zero_realParity, Pi.zero_apply,
      ← HeckeCharacter.infiniteComponent_eq_one_iff
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)]
    exact HeckeCharacter.infiniteComponent_eq_one_of_mem_range_ofRayClassCharacter ⟨η, rfl⟩
      fun w' hw' h ↦ hw (Subtype.ext h ▸ hw')
  unitaryWeight_eq_zero I hI := by
    rw [RayClassCharacter.val_toUnitaryIdealWeight,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo η
        fun h ↦ hI (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))]
  unitaryWeight_apply v hv u hu := by
    have hv' : v ∉ 𝔪.support := (𝔪.mem_support_iff v).not.mpr hv
    -- The character of `η` is its own unitary part, and its component at the uniformizer `u` is
    -- the value of `η` on the prime `v`, which is the ray-class weight at `v`.
    rw [(HeckeCharacter.unitaryPart_eq_self_iff _).mpr
        (HeckeCharacter.shift_ofRayClassCharacter η),
      HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer η hv'
        (v.isUniformizer_iff_valued_eq_exp_neg_one.mpr hu)]
    simp [Ideal.isPrimeTo_asIdeal_iff.mpr hv']

/-- The Hecke character presented by `ofRayClassCharacter η` is that of `η`. -/
@[simp]
theorem toHeckeCharacter_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).toHeckeCharacter = HeckeCharacter.ofRayClassCharacter 𝔪 η :=
  (rfl)

/-- The weight of `ofRayClassCharacter η` is the ray-class weight of `η`. -/
@[simp]
theorem unitaryWeight_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).unitaryWeight = η.toUnitaryIdealWeight :=
  (rfl)

/-- A ray class character has the zero infinity type. -/
@[simp]
theorem infinityType_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).infinityType = 0 :=
  (rfl)

/-- A ray class character has ideal-side shift `0`, as it has finite order. -/
@[simp]
theorem idealShift_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).idealShift = 0 :=
  idealShift_eq_zero_of_isFiniteOrder _ (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)

/-! ### The presented L-function -/

/-- **The presented L-function** of `χ`: the canonical meromorphic continuation from
`Re s > 1 + idealShift` of `∑_𝔞 χ_u(𝔞) N𝔞 ^ (idealShift - s)`, the norm-regrouped series of the
unitary weight at `s - idealShift`. It agrees with the series on that half-plane once a
continuation to the plane exists (`meromorphicContinuation_eqOn`), and is `0` otherwise. -/
def lFunctionC (χ : Grossencharacter K 𝔪) : ℂ → ℂ :=
  meromorphicContinuation (1 + χ.idealShift) fun s ↦
    LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift)

/-- The defining equation of the presented L-function, through which the general results on
`meromorphicContinuation` apply to it. -/
theorem lFunctionC_def (χ : Grossencharacter K 𝔪) :
    χ.lFunctionC = meromorphicContinuation (1 + χ.idealShift) fun s ↦
      LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift) :=
  (rfl)

/-- The presented L-function is in meromorphic normal form on the plane. -/
theorem meromorphicNFOn_lFunctionC (χ : Grossencharacter K 𝔪) :
    MeromorphicNFOn χ.lFunctionC univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- The presented L-function is meromorphic on the whole complex plane. -/
theorem meromorphic_lFunctionC (χ : Grossencharacter K 𝔪) : Meromorphic χ.lFunctionC :=
  meromorphicOn_univ.mp χ.meromorphicNFOn_lFunctionC.meromorphicOn

/-- The shifted Dirichlet series of `χ` is holomorphic on `Re s > 1 + idealShift`. -/
theorem analyticOnNhd_LSeries_sub_idealShift (χ : Grossencharacter K 𝔪) :
    AnalyticOnNhd ℂ
      (fun s ↦ LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift))
      {s | 1 + χ.idealShift < s.re} := by
  refine (analyticOnNhd_LSeries_of_unitary χ.unitaryWeight).comp
    (analyticOnNhd_id.sub analyticOnNhd_const) fun s hs ↦ ?_
  simp only [mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re] at hs ⊢
  linarith

/-- The presented L-function is holomorphic on `Re s > 1 + idealShift`. -/
theorem analyticOnNhd_lFunctionC (χ : Grossencharacter K 𝔪) :
    AnalyticOnNhd ℂ χ.lFunctionC {s | 1 + χ.idealShift < s.re} :=
  analyticOnNhd_meromorphicContinuation χ.analyticOnNhd_LSeries_sub_idealShift

/-- **The presented L-function of a ray class character** is its presented Hecke L-function. -/
theorem lFunctionC_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).lFunctionC = heckeLFunctionC η := by
  simp [lFunctionC_def, heckeLFunctionC_def]

end Grossencharacter

end TauCeti.LFunctions
