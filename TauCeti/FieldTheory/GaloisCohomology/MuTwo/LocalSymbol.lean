/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.IntUnitsPower
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.CupNorm
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Symbol
public import TauCeti.NumberTheory.HilbertSymbol.Norm.Character
import TauCeti.Data.ZMod.Two

/-!
# Comparing the two mod-two Kummer cups

The Kummer cup with roots-of-unity coefficients and the cup with trivial `𝔽₂` coefficients
have the same vanishing criterion. The coefficient dictionary sends the pairing selected by a
primitive second root of unity to multiplication in `𝔽₂`. Naturality of the explicit cup and
the supplied comparisons with canonical continuous cohomology then identify the two cups.

Consequently the cohomological local symbol, formed from the roots-of-unity cup and any
additive identification of its degree-two cohomology with `ZMod 2`, vanishes exactly when the
norm equation `b = x² - a y²` is solvable. Translating `0, 1 : ZMod 2` to `+1, -1`
upgrades this vanishing criterion to equality with the norm-equation Hilbert symbol. The cup
comparison itself requires no local-field hypothesis and no choice of a degree-two invariant.
With the identification above, the norm sign of `a` for `K[√d]` is negative exactly when the
Kummer cup of `a` and `d` has invariant one.

The same criterion holds after the coefficient inclusion into the Brauer group, which is
injective because `2` is invertible: the Kummer-cup Brauer class of `a` and `b` vanishes exactly
when `(a, b) = 1`. So any injective additive map from the Brauer group to `ZMod 2`, such as the
real invariant `Br ℝ ≃ ZMod 2`, reads the Hilbert symbol off that class as a sign.

## References

* J.-P. Serre, *Local Fields*, GTM 67 (1979), XIV §2, Propositions 4–5.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, second edition,
  (6.2.1)–(6.2.2).
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology _root_.ContinuousCohomology

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

attribute [local instance] TopRep.distribMulAction

/-- The `μ₂ ≃ 𝔽₂` dictionary carries the pairing of a primitive second root of unity to
multiplication in `𝔽₂`. -/
theorem kummerCoeffEquiv_kummerCoeffPairing {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
    (x y : KummerCoeff K 2) :
    kummerCoeffEquiv K (ClassFieldTheory.kummerCoeffPairing
        (ClassFieldTheory.kummerCupPairing ζ hζ) x y) =
      trivialF2Pairing (AbsoluteGaloisGroup K) (kummerCoeffEquiv K x) (kummerCoeffEquiv K y) := by
  rcases eq_zero_or_eq_mu2NegOne x with rfl | rfl
  · simp
  · have hp : ClassFieldTheory.kummerCoeffPairing
        (ClassFieldTheory.kummerCupPairing ζ hζ) mu2NegOne y = y := by
      apply (galRepOfModuleEquiv (ZMod 2) K (KummerCoeff K 2)).injective
      rw [ClassFieldTheory.galRepOfModuleEquiv_kummerCoeffPairing]
      simpa using ClassFieldTheory.kummerCupPairing_bil_apply ζ hζ
        (x := galRepOfModuleEquiv (ZMod 2) K (KummerCoeff K 2) mu2NegOne) (i := 1)
        (by simp [hζ.eq_neg_one_of_two_right])
        (galRepOfModuleEquiv (ZMod 2) K (KummerCoeff K 2) y)
    simp [hp, trivialF2Pairing_apply]

private theorem explicitCup11_kummerCoeffPairing_eq_zero_iff {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (x y : H1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)) :
    explicitCup11 (AbsoluteGaloisGroup K) _ _ _
        (ClassFieldTheory.kummerCoeffPairing (ClassFieldTheory.kummerCupPairing ζ hζ))
        continuous_of_discreteTopology
        (ClassFieldTheory.kummerCoeffPairing_smul _) x y = 0 ↔
      explicitCup11 (AbsoluteGaloisGroup K) _ _ _ (trivialF2Pairing (AbsoluteGaloisGroup K))
        continuous_of_discreteTopology (trivialF2Pairing_smul_smul _)
        (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K 2) (kummerCoeffEquiv K)
          continuous_of_discreteTopology continuous_of_discreteTopology
          (kummerCoeffEquiv_equivariant K) x)
        (explicitCoeff1Equiv (AbsoluteGaloisGroup K) (KummerCoeff K 2) (kummerCoeffEquiv K)
          continuous_of_discreteTopology continuous_of_discreteTopology
          (kummerCoeffEquiv_equivariant K) y) = 0 := by
  let G := AbsoluteGaloisGroup K
  let P := ClassFieldTheory.kummerCupPairing ζ hζ
  let e := kummerCoeffEquiv K
  let f : KummerCoeff K 2 →+[G] (trivialF2 G).V :=
    { e.toAddMonoidHom with map_smul' := kummerCoeffEquiv_equivariant K }
  have hn := explicitCoeff2_explicitCup11 G (KummerCoeff K 2) (KummerCoeff K 2)
    (KummerCoeff K 2) (trivialF2 G).V (trivialF2 G).V (trivialF2 G).V
    (ClassFieldTheory.kummerCoeffPairing P) continuous_of_discreteTopology
    (ClassFieldTheory.kummerCoeffPairing_smul P)
    (trivialF2Pairing G) continuous_of_discreteTopology (trivialF2Pairing_smul_smul G)
    f f f continuous_of_discreteTopology continuous_of_discreteTopology
    continuous_of_discreteTopology (kummerCoeffEquiv_kummerCoeffPairing hζ) x y
  simp only [explicitCoeff1Equiv_apply]
  rw [← hn]
  simpa only [explicitCoeff2Equiv_apply] using
    (AddEquiv.map_eq_zero_iff (explicitCoeff2Equiv G (KummerCoeff K 2) e
      continuous_of_discreteTopology continuous_of_discreteTopology
      (kummerCoeffEquiv_equivariant K))
      (x := explicitCup11 G _ _ _ (ClassFieldTheory.kummerCoeffPairing P)
        continuous_of_discreteTopology (ClassFieldTheory.kummerCoeffPairing_smul P) x y)).symm

/-- Transporting arbitrary degree-one classes through the two coefficient dictionaries
preserves cup vanishing: the roots-of-unity cup vanishes exactly when the corresponding
trivial-`𝔽₂` cup does. -/
theorem cup_galRepOfModuleH1Equiv_eq_zero_iff {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
    (x y : H1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)) :
    (ClassFieldTheory.kummerCupPairing ζ hζ).cup 1 1
        (galRepOfModuleH1Equiv (ZMod 2) K (KummerCoeff K 2) x)
        (galRepOfModuleH1Equiv (ZMod 2) K (KummerCoeff K 2) y) = 0 ↔
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1
        ((kummerCohomMap K).hom
          (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K 2) x))
        ((kummerCohomMap K).hom
          (explicitH1AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K 2) y))
        = 0 := by
  let G := AbsoluteGaloisGroup K
  -- Give instance search the Hausdorff separation data of the Krull topology explicitly.
  let : T2Space G := krullTopology_t2 (K := K) (L := SeparableClosure K)
  let : R1Space G := T2Space.r1Space
  let : LocallyCompactSpace G := WeaklyLocallyCompactSpace.locallyCompactSpace
  have ht (z : continuousCohomology 2 (ofDiscreteModule ℤ G (trivialF2 G).V)) :=
    map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (eqToHom (congrArg (continuousCohomology 2) (ofDiscreteModule_trivialF2 G)))).1 (x := z)
  -- Naturality identifies each canonical cup with its explicit cup; all degree-two
  -- transports are injective, so only the explicit coefficient comparison remains.
  simpa only [ClassFieldTheory.cup_galRepOfModuleH1Equiv, AddEquiv.map_eq_zero_iff,
    kummerCohomMap_explicitH1, trivialF2TopPairing_cup_one_one_explicitH1, ht] using
    explicitCup11_kummerCoeffPairing_eq_zero_iff hζ x y

/-- The roots-of-unity cup and the trivial-`𝔽₂` cup have the same vanishing criterion on
Kummer classes, over every field in which `2` is invertible. -/
@[simp]
theorem cup_muNRep_kummerClass_eq_zero_iff {ζ : K} (hζ : IsPrimitiveRoot ζ 2) (a b : Kˣ) :
    (ClassFieldTheory.kummerCupPairing ζ hζ).cup 1 1
        (ClassFieldTheory.kummerClass K (isUnit_of_invertible (2 : K)) a)
        (ClassFieldTheory.kummerClass K (isUnit_of_invertible (2 : K)) b) = 0 ↔
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1
        (kummerClass a) (kummerClass b) = 0 := by
  -- `kummerClass` has an unexposed body in `Basic`, so the imported characteristic
  -- lemma is needed to identify its canonical Kummer map without unfolding it.
  simpa only [ClassFieldTheory.kummerClass_eq_galRepOfModuleH1Equiv_kummerMap,
    kummerClass_def, explicitIso_kummerMap] using
    cup_galRepOfModuleH1Equiv_eq_zero_iff hζ
      (Multiplicative.toAdd (kummerMap K 2 (isUnit_of_invertible (2 : K)) a))
      (Multiplicative.toAdd (kummerMap K 2 (isUnit_of_invertible (2 : K)) b))

/-- The mod-two local symbol vanishes exactly when the canonical trivial-`𝔽₂` Kummer cup
vanishes. The statement is independent of the additive degree-two identification. -/
theorem localSymbol_eq_zero_iff_cup {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
    (tr : continuousCohomology 2 (ClassFieldTheory.muNRep 2 K) ≃+ ZMod 2) (a b : Kˣ) :
    ClassFieldTheory.localSymbol (ClassFieldTheory.kummerCupPairing ζ hζ) tr
        (ClassFieldTheory.kummerClass K (isUnit_of_invertible (2 : K)) a)
        (ClassFieldTheory.kummerClass K (isUnit_of_invertible (2 : K)) b) = 0 ↔
      (trivialF2TopPairing (AbsoluteGaloisGroup K)).cup 1 1
        (kummerClass a) (kummerClass b) = 0 := by
  rw [ClassFieldTheory.localSymbol_apply, tr.map_eq_zero_iff]
  exact cup_muNRep_kummerClass_eq_zero_iff hζ a b

/-- The roots-of-unity local symbol vanishes exactly when the norm-equation Hilbert symbol
is `1`. This criterion applies to any additive identification of degree-two cohomology. -/
theorem localSymbol_eq_zero_iff_hilbertSymbol_eq_one
    {F : Type u} [Field F] [Invertible (2 : F)] {ζ : F} (hζ : IsPrimitiveRoot ζ 2)
    (tr : continuousCohomology 2 (ClassFieldTheory.muNRep 2 F) ≃+ ZMod 2) (a b : Fˣ) :
    ClassFieldTheory.localSymbol (ClassFieldTheory.kummerCupPairing ζ hζ) tr
        (ClassFieldTheory.kummerClass F (isUnit_of_invertible (2 : F)) a)
        (ClassFieldTheory.kummerClass F (isUnit_of_invertible (2 : F)) b) = 0 ↔
      hilbertSymbol a b = 1 :=
  (localSymbol_eq_zero_iff_cup hζ tr a b).trans
    (cup_kummerClass_eq_zero_iff_hilbertSymbol_eq_one a b)

/-- The cohomological mod-two local symbol detects solvability of the quadratic norm equation. -/
theorem localSymbol_eq_zero_iff
    {F : Type u} [Field F] [Invertible (2 : F)] {ζ : F} (hζ : IsPrimitiveRoot ζ 2)
    (tr : continuousCohomology 2 (ClassFieldTheory.muNRep 2 F) ≃+ ZMod 2) (a b : Fˣ) :
    ClassFieldTheory.localSymbol (ClassFieldTheory.kummerCupPairing ζ hζ) tr
        (ClassFieldTheory.kummerClass F (isUnit_of_invertible (2 : F)) a)
        (ClassFieldTheory.kummerClass F (isUnit_of_invertible (2 : F)) b) = 0 ↔
      ∃ x y : F, (b : F) = x ^ 2 - (a : F) * y ^ 2 :=
  (localSymbol_eq_zero_iff_hilbertSymbol_eq_one hζ tr a b).trans (hilbertSymbol_eq_one_iff a b)

/-- The norm-equation Hilbert symbol agrees with the cohomological mod-two local symbol after
translating its additive invariant to a sign. -/
theorem hilbertSymbol_eq_cohomological
    {F : Type u} [Field F] [Invertible (2 : F)] {ζ : F} (hζ : IsPrimitiveRoot ζ 2)
    (tr : continuousCohomology 2 (ClassFieldTheory.muNRep 2 F) ≃+ ZMod 2) (a b : Fˣ) :
    hilbertSymbol a b =
      (-1 : ℤˣ) ^ (ClassFieldTheory.localSymbol (ClassFieldTheory.kummerCupPairing ζ hζ) tr
        (ClassFieldTheory.kummerClass F (isUnit_of_invertible (2 : F)) a)
        (ClassFieldTheory.kummerClass F (isUnit_of_invertible (2 : F)) b)) :=
  (eq_neg_one_uzpow_iff _ _).mpr (localSymbol_eq_zero_iff_hilbertSymbol_eq_one hζ tr a b).symm

/-- **The Kummer-cup Brauer class detects the Hilbert symbol.** The Brauer class of the cup of the
Kummer classes of `a` and `b` vanishes exactly when the norm-equation Hilbert symbol `(a, b)` is
`1`. The coefficient inclusion into the Brauer group is injective because `2` is invertible. -/
theorem kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one
    {F : Type u} [Field F] [Invertible (2 : F)] {ζ : F} (hζ : IsPrimitiveRoot ζ 2) (a b : Fˣ) :
    ClassFieldTheory.kummerBrauerClass ζ hζ a b = 0 ↔ hilbertSymbol a b = 1 := by
  rw [ClassFieldTheory.kummerBrauerClass_def,
    map_eq_zero_iff _ (ClassFieldTheory.h2MuToBr_injective 2 F (isUnit_of_invertible _))]
  exact (cup_muNRep_kummerClass_eq_zero_iff hζ a b).trans
    (cup_kummerClass_eq_zero_iff_hilbertSymbol_eq_one a b)

/-- The norm-equation Hilbert symbol is the sign of the Kummer-cup Brauer class, read in `ZMod 2`
through any injective additive map on the Brauer group. -/
theorem hilbertSymbol_eq_neg_one_uzpow_kummerBrauerClass
    {F : Type u} [Field F] [Invertible (2 : F)] {ζ : F} (hζ : IsPrimitiveRoot ζ 2)
    {f : ClassFieldTheory.Br F →+ ZMod 2} (hf : Function.Injective f) (a b : Fˣ) :
    hilbertSymbol a b = (-1 : ℤˣ) ^ f (ClassFieldTheory.kummerBrauerClass ζ hζ a b) :=
  (eq_neg_one_uzpow_iff _ _).mpr
    ((kummerBrauerClass_eq_zero_iff_hilbertSymbol_eq_one hζ a b).symm.trans
      (map_eq_zero_iff f hf).symm)

end TauCeti

namespace Units
open TauCeti TauCeti.ClassFieldTheory
/-- An additive identification of `H²(G_K, μ₂)` with `ZMod 2` bounds the norm index of `K[√d]`. -/
theorem index_normGroup_quadraticAlgebra_dvd_two_of_continuousCohomology_muNRep_addEquiv_zmod_two
    {F : Type*} [Field F] (d : Fˣ) (tr : continuousCohomology 2 (muNRep 2 F) ≃+ ZMod 2) :
    (normGroup F (QuadraticAlgebra F (d : F) 0)).index ∣ 2 := by
  have := tr.toEquiv.nontrivial
  have hζ : IsPrimitiveRoot (-1 : F) 2 := IsPrimitiveRoot.neg_one _
    (ringChar_ne_of_nontrivial_continuousCohomology_muNRep (K := F) (i := 2) 2)
  let : Invertible (2 : F) := invertibleOfNonzero (by simpa using hζ.neZero'.out)
  rw [normGroup_def, range_normUnits_quadraticAlgebra,
    ← hilbertSymbol_mul_iff_quadraticNormSubgroup_index_dvd_two]
  intro b c
  simp only [hilbertSymbol_eq_cohomological hζ tr, localSymbol_kummerClass_mul_right, uzpow_add]

variable {K : Type*} [Field K] (d : Kˣ) {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
  (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
/-- For a primitive second root `ζ`, the sign at `a` is −1 iff `tr` sends the cup of the
Kummer classes of `a` and `d`, in that order under `kummerCupPairing ζ hζ`, to one. -/
theorem normCharacter_eq_neg_one_iff_localSymbol_eq_one (a : Kˣ) :
    normCharacter K (QuadraticAlgebra K (d : K) 0) a = -1 ↔
      localSymbol (kummerCupPairing ζ hζ) tr
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit d) = 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero (by simpa using hζ.neZero'.out)
  have hi :=
    d.index_normGroup_quadraticAlgebra_dvd_two_of_continuousCohomology_muNRep_addEquiv_zmod_two tr
  rw [normGroup_def, range_normUnits_quadraticAlgebra] at hi
  rw [normCharacter_quadraticAlgebra_apply _ hi, hilbertSymbol_comm, ← Int.units_ne_iff_eq_neg]
  exact (not_congr (localSymbol_eq_zero_iff_hilbertSymbol_eq_one hζ tr a d).symm).trans
    ZMod.ne_zero_iff_eq_one
end Units
