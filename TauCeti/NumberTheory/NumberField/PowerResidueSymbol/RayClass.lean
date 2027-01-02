/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Basic
public import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Ideal
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Basic
import TauCeti.NumberTheory.NumberField.PowerResidueSymbol.Frobenius
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Data.ZMod.Pow

/-!
# Fixed-numerator power residue characters

For an integral nonzero radicand `a` over a number field containing the `n`-th roots of unity,
its power residue symbols are the values of a ray class character outside the primes dividing
`n a`. The modulus is obtained from the conductor of the radical extension by including those
primes. The character is the Kummer character of the radical composed with ray class reciprocity.

`RingHom.exists_rayClassCharacter_powerResidueSymbolIdeal` supplies such a character. The
product and power laws identify characters with numerators that are related multiplicatively
after inducing them to a common modulus.

For finitely many nonzero numerators `g i`,
`RingHom.exists_rayClassCharacter_powerResidueSymbolIdeal_prod_pow` places the characters of all
the products `∏ g i ^ e i` on one modulus, supported on the primes dividing `n ∏ g i`. Since these
characters have order dividing `n`, they are indexed by the exponents modulo `n` and form a finite
family.

## References

* J. S. Milne, *Class Field Theory*, Chapter VIII, §§5.3 and 5.5.
* OpenAI, *The Quasi-Riemann Hypothesis: A Zero-Free Half-Plane Re(s) > 7/8*, Lemma 4.1.
-/

public section

noncomputable section

open NumberField Ideal IsDedekindDomain IntermediateField
open scoped IntermediateField

namespace TauCeti.GlobalNumberFields

open ClassFieldTheory

section Character

variable {K : Type*} [Field K] [NumberField K]
  {n : ℕ} [HasEnoughRootsOfUnity (𝓞 K) n]

/-- A ray class character agreeing with a fixed-numerator power residue symbol on the primes
outside the modulus agrees on every nonzero integral ideal prime to it. -/
theorem RayClassCharacter.coe_idealClass_eq_powerResidueSymbolIdeal_of_prime
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) (a : 𝓞 K)
    (hprime : ∀ (v : HeightOneSpectrum (𝓞 K)) (h : v.asIdeal ∈ integralIdealsPrimeTo 𝔪),
      (χ (idealClass 𝔪 ⟨v.asIdeal, h⟩) : ℂ) =
        ι (powerResidueSymbolIdeal v.asIdeal n (Ideal.Quotient.mk _ a)))
    (I : integralIdealsPrimeTo 𝔪) :
    (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
      (Ideal.Quotient.mk _ a)) := by
  let symbol : integralIdealsPrimeTo 𝔪 →* ℂ :=
    { toFun := fun J ↦ ι (powerResidueSymbolIdeal (J : Ideal (𝓞 K)) n (Ideal.Quotient.mk _ a))
      map_one' := by
        rw [Submonoid.coe_one, Ideal.one_eq_top, powerResidueSymbolIdeal_top, map_one]
      map_mul' := fun J J' ↦ by
        rw [Submonoid.coe_mul, powerResidueSymbolIdeal_mul_right
          (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp J.property).1
          (NumberFieldArithmetic.mem_integralIdealsAway_iff.mp J'.property).1, map_mul] }
  have heq : (Units.coeHom ℂ).comp χ.onIdeals = symbol := by
    apply NumberFieldArithmetic.integralIdealsAway_hom_ext
    intro v hv
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, onIdeals_apply, symbol,
      MonoidHom.coe_mk, OneHom.coe_mk]
    exact hprime v hv
  simpa only [MonoidHom.comp_apply, Units.coeHom_apply, onIdeals_apply, symbol,
    MonoidHom.coe_mk, OneHom.coe_mk] using DFunLike.congr_fun heq I

end Character

section Reciprocity

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {n : ℕ} [HasEnoughRootsOfUnity (𝓞 K) n]

/-- For an integral radical, an admissible modulus whose support contains all primes dividing
the exponent or radicand admits a ray class character agreeing with the fixed-numerator power
residue symbol on every integral ideal prime to the modulus. -/
theorem _root_.RingHom.exists_rayClassCharacter_of_pow_eq [IsAbelianGalois K L]
    (ι : 𝓞 K →+* ℂ) {a : 𝓞 K} (ha : a ≠ 0) {β : 𝓞 L}
    (hβ : β ^ n = algebraMap (𝓞 K) (𝓞 L) a) {𝔪 : Modulus K}
    (hm : IsAdmissibleModulus K L 𝔪)
    (hs : ∀ v : HeightOneSpectrum (𝓞 K),
      (n : 𝓞 K) * a ∈ v.asIdeal → v ∈ 𝔪.support) :
    ∃ χ : RayClassCharacter 𝔪, ∀ I : integralIdealsPrimeTo 𝔪,
      (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ a)) := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · -- Here `a = 1`, and the trivial character represents the symbol.
    obtain rfl : a = 1 := FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L) (by simpa using hβ.symm)
    exact ⟨1, fun I ↦ by simp⟩
  have := NeZero.mk hn₀
  have hβL : (β : L) ^ n = algebraMap K L (a : K) := by
    simpa [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap (𝓞 L) L) hβ
  have hβ0 := ne_zero_of_pow_eq_algebraMap
    (a := Units.mk0 (a : K) (RingOfIntegers.coe_ne_zero_iff.mpr ha)) hβL
  let e := rootsOfUnityEquivOfPrimitiveRoots (FaithfulSMul.algebraMap_injective (𝓞 K) L)
    (HasEnoughRootsOfUnity.primitiveRoots_nonempty (𝓞 K) n)
  let : HasEnoughRootsOfUnity K n := HasEnoughRootsOfUnity.of_injective
    (n := n) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  let κ := e.symm.toMonoidHom.comp (kummerCharacterOfPowEq hβ0 hβL)
  let χ : RayClassCharacter 𝔪 := (Units.map ι).comp ((rootsOfUnity n (𝓞 K)).subtype.comp
    (κ.comp (rayClassArtinMap 𝔪 hm)))
  have hprime (v : HeightOneSpectrum (𝓞 K)) (h : v.asIdeal ∈ integralIdealsPrimeTo 𝔪) :
      (χ (idealClass 𝔪 ⟨v.asIdeal, h⟩) : ℂ) =
        ι (powerResidueSymbolIdeal v.asIdeal n (Ideal.Quotient.mk _ a)) := by
    have hv : v ∉ 𝔪.support := Ideal.isPrimeTo_asIdeal_iff.mp
      (NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mp h)
    have hna : (n : 𝓞 K) * a ∉ v.asIdeal := fun hmem ↦ hv (hs v hmem)
    have hn : (n : 𝓞 K) ∉ v.asIdeal := fun hmem ↦ hna (v.asIdeal.mul_mem_right a hmem)
    have ha' : a ∉ v.asIdeal := fun hmem ↦ hna (v.asIdeal.mul_mem_left _ hmem)
    let P := v.asIdeal
    have : P.IsMaximal := v.isPrime.isMaximal v.ne_bot
    have hP : (absNorm P).Coprime n := absNorm_coprime_of_isCoprime_span_natCast <| by
      rw [Ideal.isCoprime_iff_codisjoint, ← (inferInstance : P.IsMaximal).out.not_le_iff_codisjoint,
        Ideal.span_singleton_le_iff_mem]
      exact hn
    obtain ⟨Q, hQ, hQP⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 L)))
    have hσ := isArithFrobAt_rayClassArtinMap_idealClass hm ⟨v.asIdeal, h⟩ Q
    have hval := hσ.apply_eq_powerResidueSymbol_mul hP ha' hβ
    rw [powerResidueSymbolIdeal_of_isMaximal]
    let g := rayClassArtinMap 𝔪 hm (idealClass 𝔪 ⟨v.asIdeal, h⟩)
    have hκ : ((κ g : (𝓞 K)ˣ) : 𝓞 K) = powerResidueSymbol P n (Ideal.Quotient.mk P a) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) L
      simp only [g, κ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e,
        rootsOfUnityEquivOfPrimitiveRoots_symm_apply, coe_kummerCharacterOfPowEq_apply,
        hval, mul_div_cancel_right₀ _ hβ0]
    simpa [χ, MonoidHom.comp_apply, Units.coe_map, Subgroup.subtype_apply, P, g] using
      congrArg ι hκ
  exact ⟨χ, χ.coe_idealClass_eq_powerResidueSymbolIdeal_of_prime ι a hprime⟩

open Polynomial in
/-- **Fixed-numerator theorem.** Given a nonzero algebraic integer `a`, the degree-`n` power
residue symbols with numerator `a` are the values of a ray class character. Its modulus has
finite support exactly the primes dividing `n a`, and its infinite part is empty when `n > 2`.
Every nonzero integral ideal prime to `n a` is therefore in the domain of the displayed formula. -/
theorem _root_.RingHom.exists_rayClassCharacter_powerResidueSymbolIdeal [NeZero n]
    (ι : 𝓞 K →+* ℂ) {a : 𝓞 K} (ha : a ≠ 0) :
    ∃ (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪),
      (∀ v : HeightOneSpectrum (𝓞 K),
        v ∈ 𝔪.support ↔ (n : 𝓞 K) * a ∈ v.asIdeal) ∧
      (2 < n → 𝔪.infinitePart = ∅) ∧
      ∀ I : integralIdealsPrimeTo 𝔪,
        (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
          (Ideal.Quotient.mk _ a)) := by
  classical
  let : HasEnoughRootsOfUnity K n := HasEnoughRootsOfUnity.of_injective
    (n := n) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let E := (X ^ n - C (a : K)).SplittingField
  let x := rootOfSplitsXPowSubC (NeZero.pos n) (a : K) E
  let M := K⟮x⟯
  let y := AdjoinSimple.gen K x
  have hy : y ^ n = algebraMap K M (a : K) :=
    (AdjoinSimple.gen_pow_eq_algebraMap_iff).mpr (rootOfSplitsXPowSubC_pow (a : K) E)
  have hgen : K⟮y⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top x
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois K M := isGalois_of_pow_eq_of_adjoin_eq_top hζ hy hgen
  have : IsCyclic Gal(M/K) := isCyclic_of_pow_eq_of_adjoin_eq_top hζ hy hgen
  have : IsAbelianGalois K M := IsAbelianGalois.of_isCyclic K M
  let β : 𝓞 M := ⟨y, IsIntegral.of_pow (NeZero.pos n)
    (hy ▸ a.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ K M))⟩
  have hβ : β ^ n = algebraMap (𝓞 K) (𝓞 M) a := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_pow, ← IsScalarTower.algebraMap_apply, ← RingOfIntegers.coe_eq_algebraMap]
    exact hy.trans (by rw [IsScalarTower.algebraMap_apply (𝓞 K) K M,
      ← RingOfIntegers.coe_eq_algebraMap])
  let 𝔣 := abelianConductor K M
  let 𝔯 := Modulus.ofIdeal (Ideal.span {(n : 𝓞 K) * a})
    (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) ha))
  let 𝔪 := 𝔣 * 𝔯
  have hs (v : HeightOneSpectrum (𝓞 K)) :
      v ∈ 𝔪.support ↔ (n : 𝓞 K) * a ∈ v.asIdeal := by
    have hr : v ∈ 𝔯.support ↔ (n : 𝓞 K) * a ∈ v.asIdeal := by
      rw [Modulus.mem_support_iff, Modulus.ofIdeal_finitePart, Ideal.dvd_span_singleton]
    rw [Modulus.support_mul, Finset.mem_union, hr, or_iff_right_of_imp]
    intro hv
    by_contra hn
    exact (notMem_support_abelianConductor_iff.mpr
      (TauCeti.NumberField.isUnramifiedIn_of_pow_eq hgen hβ hn)) hv
  obtain ⟨χ, hχ⟩ := ι.exists_rayClassCharacter_of_pow_eq ha hβ
    ((isAdmissibleModulus_abelianConductor K M).of_dvd (Modulus.dvd_mul_right 𝔣 𝔯))
    (fun v ↦ (hs v).mpr)
  refine ⟨𝔪, χ, hs, fun hn ↦ ?_, hχ⟩
  have : IsTotallyComplex K :=
    nrRealPlaces_eq_zero_iff.mp
      (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hn hζ)
  exact 𝔪.infinitePart_eq_empty

end Reciprocity

section Character

variable {K : Type*} [Field K] [NumberField K]
  {n : ℕ} [HasEnoughRootsOfUnity (𝓞 K) n]

/-- The product of two fixed-numerator characters on a common modulus represents the product
of their numerators. Characters originally at different moduli can be induced to a common
multiple using `RayClassCharacter.induced`. -/
theorem RayClassCharacter.coe_mul_idealClass_eq_powerResidueSymbolIdeal
    {𝔪 : Modulus K} (χ ψ : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) {a b : 𝓞 K}
    (I : integralIdealsPrimeTo 𝔪)
    (hχ : (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
      (Ideal.Quotient.mk _ a)))
    (hψ : (ψ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
      (Ideal.Quotient.mk _ b))) :
    ((χ * ψ) (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
      (Ideal.Quotient.mk _ (a * b))) := by
  rw [mul_apply, Units.val_mul, hχ, hψ, map_mul, map_mul, map_mul]

/-- On a common modulus, a character representing the symbol of `a * b` equals the product
of characters representing the individual symbols of `a` and `b`. -/
theorem RayClassCharacter.eq_mul_of_powerResidueSymbolIdeal
    {𝔪 : Modulus K} (χ ψ η : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) {a b : 𝓞 K}
    (hχ : ∀ I : integralIdealsPrimeTo 𝔪,
      (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ a)))
    (hψ : ∀ I : integralIdealsPrimeTo 𝔪,
      (ψ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ b)))
    (hη : ∀ I : integralIdealsPrimeTo 𝔪,
      (η (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ (a * b)))) : η = χ * ψ := by
  apply RayClassCharacter.ext
  intro I
  apply Units.ext
  simp only [RayClassCharacter.onIdeals_apply]
  rw [hη I, χ.coe_mul_idealClass_eq_powerResidueSymbolIdeal ψ ι I (hχ I) (hψ I)]

/-- Multiplying the numerator by an `n`-th power leaves its ray class character unchanged on a
common modulus. -/
theorem RayClassCharacter.eq_of_powerResidueSymbolIdeal_mul_pow
    {𝔪 : Modulus K} (χ ψ : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) {a b : 𝓞 K}
    (hχ : ∀ I : integralIdealsPrimeTo 𝔪,
      (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ a)))
    (hψ : ∀ I : integralIdealsPrimeTo 𝔪,
      (ψ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ (a * b ^ n)))) : ψ = χ := by
  apply RayClassCharacter.ext
  intro I
  apply Units.ext
  simp only [RayClassCharacter.onIdeals_apply]
  have h := hψ I
  rw [map_mul (Ideal.Quotient.mk _), map_mul (powerResidueSymbolIdeal _ n),
    map_pow (Ideal.Quotient.mk _), map_pow (powerResidueSymbolIdeal _ n)] at h
  rcases eq_or_ne n 0 with rfl | hn
  · rwa [pow_zero, mul_one, ← hχ I] at h
  rcases powerResidueSymbolIdeal_eq_zero_or_pow_eq_one (I : Ideal (𝓞 K))
      (Ideal.Quotient.mk _ b) (n := n) with h0 | h1
  · rw [h0, zero_pow hn, mul_zero, map_zero] at h
    exact False.elim ((ψ (idealClass 𝔪 I)).ne_zero h)
  · rwa [h1, mul_one, ← hχ I] at h

/-- A fixed-numerator character representing the symbol of an `n`-th power is trivial. -/
theorem RayClassCharacter.eq_one_of_powerResidueSymbolIdeal_pow
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) {a : 𝓞 K}
    (hχ : ∀ I : integralIdealsPrimeTo 𝔪,
      (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ (a ^ n)))) : χ = 1 :=
  RayClassCharacter.eq_of_powerResidueSymbolIdeal_mul_pow 1 χ ι (a := 1) (b := a)
    (fun I ↦ by simp) (fun I ↦ by simpa only [one_mul] using hχ I)

/-- A fixed-numerator character has order dividing `n`: its values are `n`-th roots of unity. -/
theorem RayClassCharacter.pow_eq_one_of_powerResidueSymbolIdeal
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) {a : 𝓞 K}
    (hχ : ∀ I : integralIdealsPrimeTo 𝔪,
      (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ a))) : χ ^ n = 1 :=
  -- `χ ^ n` represents the symbol of the `n`-th power `a ^ n`.
  (χ ^ n).eq_one_of_powerResidueSymbolIdeal_pow ι (a := a) fun I ↦ by
    rw [pow_apply, Units.val_pow_eq_pow_val, hχ I, map_pow, map_pow, map_pow]

/-- Inducing a fixed-numerator character to a multiple of its modulus gives the fixed-numerator
character of the same numerator at the larger modulus. -/
theorem RayClassCharacter.coe_induced_idealClass_eq_powerResidueSymbolIdeal
    {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (χ : RayClassCharacter 𝔪) (ι : 𝓞 K →+* ℂ) {a : 𝓞 K}
    (hχ : ∀ I : integralIdealsPrimeTo 𝔪,
      (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
        (Ideal.Quotient.mk _ a)))
    (I : integralIdealsPrimeTo 𝔫) :
    (χ.induced h (idealClass 𝔫 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
      (Ideal.Quotient.mk _ a)) := by
  rw [← onIdeals_apply, onIdeals_induced, onIdeals_apply, hχ,
    coe_integralIdealsPrimeToInclusion]

end Character

section Family

variable {K : Type} [Field K] [NumberField K]
  {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity (𝓞 K) n]

-- Build the common modulus one numerator at a time, starting from the modulus `(n)`.
private theorem exists_modulus_forall_mem_rayClassCharacter (ι : 𝓞 K →+* ℂ) {β : Type*}
    (g : β → 𝓞 K) (s : Finset β) (hg : ∀ i ∈ s, g i ≠ 0) :
    ∃ 𝔪 : Modulus K,
      (∀ v : HeightOneSpectrum (𝓞 K),
        v ∈ 𝔪.support ↔ (n : 𝓞 K) * ∏ i ∈ s, g i ∈ v.asIdeal) ∧
      (2 < n → 𝔪.infinitePart = ∅) ∧
      ∀ i ∈ s, ∃ χ : RayClassCharacter 𝔪, ∀ I : integralIdealsPrimeTo 𝔪,
        (χ (idealClass 𝔪 I) : ℂ) = ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
          (Ideal.Quotient.mk _ (g i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Modulus.spanNat K n, fun v ↦ ?_, fun _ ↦ Modulus.spanNat_infinitePart n, by simp⟩
    rw [Modulus.mem_support_iff, Modulus.spanNat_finitePart, Ideal.dvd_span_singleton,
      Finset.prod_empty, mul_one]
  | insert j s hj ih =>
    obtain ⟨𝔪, hs, hinf, hχ⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    obtain ⟨𝔪j, χj, hsj, hinfj, hχj⟩ :=
      ι.exists_rayClassCharacter_powerResidueSymbolIdeal (n := n)
        (hg j (Finset.mem_insert_self j s))
    refine ⟨𝔪j * 𝔪, fun v ↦ ?_, fun h2 ↦ ?_, ?_⟩
    · have hv := v.isPrime
      rw [Modulus.support_mul, Finset.mem_union, hsj, hs, Finset.prod_insert hj]
      simp only [hv.mul_mem_iff_mem_or_mem]
      tauto
    · rw [Modulus.mul_infinitePart, hinfj h2, hinf h2, Finset.empty_union]
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨χj.induced (Modulus.dvd_mul_right _ _),
          χj.coe_induced_idealClass_eq_powerResidueSymbolIdeal _ ι hχj⟩
      · obtain ⟨χ, hχ⟩ := hχ i hi
        exact ⟨χ.induced (Modulus.dvd_mul_left _ _),
          χ.coe_induced_idealClass_eq_powerResidueSymbolIdeal _ ι hχ⟩

/-- **Finite families of fixed-numerator characters.** Given finitely many nonzero algebraic
integers `g i`, there is one modulus `𝔪`, with finite support exactly the primes dividing
`n ∏ g i` and with empty infinite part when `n > 2`, carrying ray class characters `Ψ r` indexed
by exponent vectors `r` modulo `n`, such that for every exponent vector `e` the symbols
`(∏ g i ^ e i / I)ₙ` are the values of `Ψ (e mod n)` on the ideals `I` prime to `𝔪`. In
particular these symbols depend only on the residues of the exponents modulo `n`, and they form
at most `n ^ card β` characters. -/
theorem _root_.RingHom.exists_rayClassCharacter_powerResidueSymbolIdeal_prod_pow
    (ι : 𝓞 K →+* ℂ) {β : Type*} [Fintype β] {g : β → 𝓞 K} (hg : ∀ i, g i ≠ 0) :
    ∃ (𝔪 : Modulus K) (Ψ : (β → ZMod n) → RayClassCharacter 𝔪),
      (∀ v : HeightOneSpectrum (𝓞 K),
        v ∈ 𝔪.support ↔ (n : 𝓞 K) * ∏ i, g i ∈ v.asIdeal) ∧
      (2 < n → 𝔪.infinitePart = ∅) ∧
      ∀ (e : β → ℕ) (I : integralIdealsPrimeTo 𝔪),
        (Ψ (fun i ↦ (e i : ZMod n)) (idealClass 𝔪 I) : ℂ) =
          ι (powerResidueSymbolIdeal (I : Ideal (𝓞 K)) n
            (Ideal.Quotient.mk _ (∏ i, g i ^ e i))) := by
  obtain ⟨𝔪, hs, hinf, hχ⟩ :=
    exists_modulus_forall_mem_rayClassCharacter (n := n) ι g Finset.univ fun i _ ↦ hg i
  choose χ hχ using fun i ↦ hχ i (Finset.mem_univ i)
  refine ⟨𝔪, fun r ↦ ∏ i, χ i ^ (r i).val, hs, hinf, fun e I ↦ ?_⟩
  have hpow (i : β) (c : RayClassGroup 𝔪) : χ i c ^ (e i : ZMod n).val = χ i c ^ e i := by
    have h := DFunLike.congr_fun ((χ i).pow_eq_one_of_powerResidueSymbolIdeal ι (hχ i)) c
    rw [pow_apply, one_apply] at h
    exact pow_val_natCast h (e i)
  simp only [prod_apply, pow_apply, hpow, Units.coe_prod, Units.val_pow_eq_pow_val, hχ,
    map_prod, map_pow]

end Family

end TauCeti.GlobalNumberFields
