/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SymbolAlgebra.CentralSimple
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Symbol
import TauCeti.FieldTheory.Galois.Profinite
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.SymbolAlgebra

/-!
# The Brauer symbol is the contracted Galois symbol

Let `K` be a field and `n` a natural number invertible in `K`. The Galois symbol

```text
h : K₂(K) → H²(G_K, μₙ^{⊗2}),   {a, b} ↦ (a) ⌣ (b)
```

(`TauCeti.galoisSymbol` in degree two) is defined without choosing a root of unity. A primitive
`n`-th root of unity `ζ ∈ K` gives the root contraction `c_ζ : μₙ^{⊗2} ≃ μₙ`, `ζ^i ⊗ ζ^j ↦ ζ^(i j)`,
and the Brauer symbol `β_ζ : K₂(K) → Br K` (`TauCeti.ClassFieldTheory.brauerSymbol`). This file
proves that `β_ζ` is the composite

```text
K₂(K) --h--> H²(G_K, μₙ^{⊗2}) --H²(c_ζ)--> H²(G_K, μₙ) --> Br K,
```

whose last map is induced by the inclusion of `μₙ` in the units of the separable closure
(`brauerSymbol_eq_h2MuTensorToBr_galoisSymbol`), and the same on `K₂(K)/n`
(`brauerSymbolMod_eq_h2MuTensorToBr_galoisSymbolMod`).

The composite `H²(G_K, μₙ^{⊗2}) → Br K` of the last two maps is `h2MuTensorToBr ζ hζ`. It is
injective with image the `n`-torsion of `Br K`, because `c_ζ` is an isomorphism of Galois modules
and the Kummer sequence identifies `H²(G_K, μₙ)` with `Br(K)[n]`. So `β_ζ` and `h` have the same
kernel, although `h` does not depend on `ζ`. For a single symbol this says that the cyclic algebra
`(a, b)_ζ` is split exactly when `(a) ⌣ (b) = 0` in `H²(G_K, μₙ^{⊗2})`.

The map `H²(G_K, μₙ^{⊗2}) → Br K` of `ζ` is natural in the field: for an extension `L/K`, base
change of Brauer classes corresponds to the change of field `TauCeti.kummerTensorBaseChange` on
`H²(·, μₙ^{⊗2})`, where the map over `L` is that of the image of `ζ` in `L`.

Here `μₙ^{⊗2}` is the tensor square over `ℤ` of `TauCeti.KummerCoeff K n`, the coefficients of the
Galois symbol, and `c_ζ` is the isomorphism `kummerTensorIso ζ hζ` of discrete `G_K`-modules.

## Main definitions

* `TauCeti.ClassFieldTheory.h2MuTensorToBr`: the map `H²(G_K, μₙ^{⊗2}) → Br K` attached to `ζ`.

## Main results

* `TauCeti.ClassFieldTheory.h2MuTensorToBr_injective`,
  `TauCeti.ClassFieldTheory.h2MuTensorToBr_range`: `H²(G_K, μₙ^{⊗2}) → Br K` is injective with image
  the `n`-torsion.
* `TauCeti.ClassFieldTheory.h2MuTensorToBr_cup_kummerMapCanonical`: it sends `(a) ⌣ (b)` to the
  Kummer-cup Brauer class of `(a, b)`.
* `TauCeti.ClassFieldTheory.brBaseChange_h2MuTensorToBr`: it commutes with extension of the field.
* `TauCeti.ClassFieldTheory.brauerSymbol_eq_h2MuTensorToBr_galoisSymbol`,
  `TauCeti.ClassFieldTheory.brauerSymbolMod_eq_h2MuTensorToBr_galoisSymbolMod`: the Brauer symbol is
  the contracted Galois symbol, on `K₂(K)` and on `K₂(K)/n`.
* `TauCeti.ClassFieldTheory.brauerSymbol_eq_zero_iff_galoisSymbol_eq_zero`,
  `TauCeti.ClassFieldTheory.brauerSymbolMod_eq_zero_iff_galoisSymbolMod_eq_zero`: the two symbols
  have the same kernel.
* `TauCeti.ClassFieldTheory.brauerClass_eq_one_iff_cup_kummerMapCanonical_eq_zero`: the cyclic
  algebra `(a, b)_ζ` is split if and only if `(a) ⌣ (b) = 0` in `H²(G_K, μₙ^{⊗2})`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, 6.10.1–6.10.4, pp. 242–243.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory ContCohomology DiagonalTensorPower

universe u

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)

/-- The coefficient object `μₙ^{⊗2}` of the Galois symbol on `K₂(K)`. -/
local notation "μ⊗2" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)

/-! ### From `H²(G_K, μₙ^{⊗2})` to the Brauer group -/

/-- The root contraction on cohomology, `H²(G_K, μₙ^{⊗2}) ≃+ H²(G_K, μₙ)`, with values in the
cohomology of the coefficient object `muNRep n K`. -/
private def h2MuTensorEquiv :
    continuousCohomology.{0, u, u} 2 μ⊗2 ≃+ continuousCohomology 2 (muNRep n K) :=
  ((continuousCohomologyFunctor.{0, u, u} _ _ 2).mapIso
      (kummerTensorIso ζ hζ)).toContinuousLinearEquiv.toLinearEquiv.toAddEquiv.trans <|
    (explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K n)).symm.trans
      (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n))

/-- **The map `H²(G_K, μₙ^{⊗2}) → Br K` of a primitive root `ζ`**: the root contraction
`H²(G_K, μₙ^{⊗2}) → H²(G_K, μₙ)` followed by the Kummer coefficient map
`h2MuToBr n K : H²(G_K, μₙ) → Br K`. -/
def h2MuTensorToBr : continuousCohomology.{0, u, u} 2 μ⊗2 →+ Br K :=
  (h2MuToBr n K).comp (h2MuTensorEquiv ζ hζ).toAddMonoidHom

/-- `h2MuTensorToBr ζ hζ` is the root contraction, followed by the comparison of the two coefficient
models of `μₙ` and by `h2MuToBr n K`. -/
theorem h2MuTensorToBr_apply (x : continuousCohomology.{0, u, u} 2 μ⊗2) :
    h2MuTensorToBr ζ hζ x = h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n)
      ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K n)).symm
        ((continuousCohomologyFunctor.{0, u, u} _ _ 2).map (kummerTensorIso ζ hζ).hom x))) :=
  (rfl)

/-- **The map `H²(G_K, μₙ^{⊗2}) → Br K` of a primitive root is injective.** -/
theorem h2MuTensorToBr_injective : Function.Injective (h2MuTensorToBr ζ hζ) :=
  (h2MuToBr_injective n K hζ.neZero'.out.isUnit).comp (h2MuTensorEquiv ζ hζ).injective

/-- **The image of `H²(G_K, μₙ^{⊗2})` in `Br K` is the `n`-torsion.** -/
theorem h2MuTensorToBr_range (x : Br K) : (∃ y, h2MuTensorToBr ζ hζ y = x) ↔ n • x = 0 := by
  rw [← h2MuToBr_range n K hζ.neZero'.out.isUnit]
  exact ((h2MuTensorEquiv ζ hζ).surjective.exists (p := fun z ↦ h2MuToBr n K z = x)).symm

/-- **The Brauer class of a cup product of Kummer classes**: the map `H²(G_K, μₙ^{⊗2}) → Br K` of
`ζ` sends `(a) ⌣ (b)` to the Kummer-cup Brauer class `kummerBrauerClass ζ hζ a b`. -/
-- Not `@[simp]`: the simp lemma `explicitIso_kummerMap` rewrites the canonical Kummer classes in
-- the left-hand side.
theorem h2MuTensorToBr_cup_kummerMapCanonical (a b : Kˣ) :
    h2MuTensorToBr ζ hζ ((tmulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)).cup 1 1
        (kummerMapCanonical K n hζ.neZero'.out.isUnit a).toAdd
        (kummerMapCanonical K n hζ.neZero'.out.isUnit b).toAdd) =
      kummerBrauerClass ζ hζ a b := by
  rw [h2MuTensorToBr_apply, kummerTensorIso_hom, map_tmulLiftHom_cup_tmulTopPairing _ _ 1 1]
  -- both sides are the explicit cup product of the Kummer classes along the pairing of `ζ`
  simp only [explicitIso_kummerMap, explicitAddEquiv_cup11, AddEquiv.symm_apply_apply,
    kummerBrauerClass_def, kummerClass_eq_galRepOfModuleH1Equiv_kummerMap,
    cup_galRepOfModuleH1Equiv]

/-- **The map `H²(G_K, μₙ^{⊗2}) → Br K` of a primitive root commutes with extension of the field**:
for an extension `L/K`, the base change to `L` of the Brauer class attached to `x` by `ζ` is the
class attached by the image of `ζ` in `L` to the image of `x` in `H²(G_L, μₙ^{⊗2})`. -/
theorem brBaseChange_h2MuTensorToBr (L : Type u) [Field L] [Algebra K L]
    (x : continuousCohomology.{0, u, u} 2 μ⊗2) :
    brBaseChange K L (h2MuTensorToBr ζ hζ x) =
      h2MuTensorToBr (algebraMap K L ζ) (hζ.map_of_injective (algebraMap K L).injective)
        (kummerTensorBaseChange K L n 2 2 x) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  -- the root contractions of `ζ` and of its image commute with the change of field
  have hsq := resMap_comp_map_tmulLiftHom (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
    (kummerCoeffBaseChange_smul n τ) (kummerCoeffBaseChange_smul n τ)
    (kummerCoeffPairing_smul (kummerCupPairing ζ hζ)) (kummerCoeffPairing_smul _)
    (fun x y ↦ (kummerCoeffBaseChange_kummerCoeffPairing τ ζ hζ x y).symm) 2
  rw [h2MuTensorToBr_apply, h2MuTensorToBr_apply, brBaseChange_h2MuToBr_galRepOfModuleH2Equiv n τ,
    kummerTensorIso_hom, kummerTensorIso_hom, kummerTensorBaseChange_eq_resMap n 2 2 τ]
  congr 2
  rw [AddEquiv.eq_symm_apply]
  refine (explicitH2AddEquivContinuousCohomology_map (AbsoluteGaloisGroup K) (KummerCoeff K n)
    (AbsoluteGaloisGroup L) (KummerCoeff L n) (absoluteGaloisGroupMap τ)
    (kummerCoeffBaseChange n τ) (kummerCoeffBaseChange_smul n τ) _).symm.trans ?_
  rw [AddEquiv.apply_symm_apply]
  exact congr($hsq x).symm

/-! ### The Brauer symbol and the Galois symbol -/

/-- **The Brauer symbol is the contracted Galois symbol**: on `K₂(K)`, the Brauer symbol `β_ζ` is
the Galois symbol `h : K₂(K) → H²(G_K, μₙ^{⊗2})`, followed by the root contraction of `ζ` and the
Kummer coefficient map to `Br K`. -/
theorem brauerSymbol_eq_h2MuTensorToBr_galoisSymbol (x : SymbolGroup K) :
    brauerSymbol ζ hζ x = h2MuTensorToBr ζ hζ
      (galoisSymbol hζ.neZero'.out.isUnit 2 ((MilnorK.degreeTwoEquiv K).symm x)) := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    rw [galoisSymbol_degreeTwoEquiv_symm_symbol, h2MuTensorToBr_cup_kummerMapCanonical,
      brauerSymbol_symbol]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The Brauer symbol on `K₂(K)/n` is the contracted Galois symbol on `K₂(K)/n`.** -/
theorem brauerSymbolMod_eq_h2MuTensorToBr_galoisSymbolMod
    (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    brauerSymbolMod ζ hζ x = h2MuTensorToBr ζ hζ
      (galoisSymbolMod hζ.neZero'.out.isUnit two_ne_zero
        (QuotSMulTop.map (n : ℤ) (MilnorK.degreeTwoEquiv K).symm.toLinearMap x)) := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
  rw [QuotSMulTop.map_apply_mk, galoisSymbolMod_mk, brauerSymbolMod_mk,
    LinearEquiv.coe_toLinearMap, brauerSymbol_eq_h2MuTensorToBr_galoisSymbol]

/-- **The Brauer symbol and the Galois symbol have the same kernel** on `K₂(K)`. -/
theorem brauerSymbol_eq_zero_iff_galoisSymbol_eq_zero (x : SymbolGroup K) :
    brauerSymbol ζ hζ x = 0 ↔
      galoisSymbol hζ.neZero'.out.isUnit 2 ((MilnorK.degreeTwoEquiv K).symm x) = 0 := by
  rw [brauerSymbol_eq_h2MuTensorToBr_galoisSymbol,
    map_eq_zero_iff _ (h2MuTensorToBr_injective ζ hζ)]

/-- **The Brauer symbol and the Galois symbol have the same kernel** on `K₂(K)/n`. -/
theorem brauerSymbolMod_eq_zero_iff_galoisSymbolMod_eq_zero
    (x : QuotSMulTop (n : ℤ) (SymbolGroup K)) :
    brauerSymbolMod ζ hζ x = 0 ↔
      galoisSymbolMod hζ.neZero'.out.isUnit two_ne_zero
        (QuotSMulTop.map (n : ℤ) (MilnorK.degreeTwoEquiv K).symm.toLinearMap x) = 0 := by
  rw [brauerSymbolMod_eq_h2MuTensorToBr_galoisSymbolMod,
    map_eq_zero_iff _ (h2MuTensorToBr_injective ζ hζ)]

/-- **Splitting of cyclic algebras by the Galois symbol**: for a primitive `n`-th root of unity
`ζ ∈ K` and `a, b ∈ Kˣ`, the cyclic algebra `(a, b)_ζ` is split if and only if the cup product
`(a) ⌣ (b) ∈ H²(G_K, μₙ^{⊗2})` of the Kummer classes vanishes. -/
theorem brauerClass_eq_one_iff_cup_kummerMapCanonical_eq_zero (a b : Kˣ) :
    SymbolAlgebra.brauerClass hζ a.ne_zero b.ne_zero = 1 ↔
      (tmulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)).cup 1 1
        (kummerMapCanonical K n hζ.neZero'.out.isUnit a).toAdd
        (kummerMapCanonical K n hζ.neZero'.out.isUnit b).toAdd = 0 := by
  rw [← map_eq_zero_iff _ (h2MuTensorToBr_injective ζ hζ), h2MuTensorToBr_cup_kummerMapCanonical,
    ← brauerGroupEquivBr_brauerClass, EmbeddingLike.map_eq_zero_iff, ofMul_eq_zero]

end TauCeti.ClassFieldTheory
