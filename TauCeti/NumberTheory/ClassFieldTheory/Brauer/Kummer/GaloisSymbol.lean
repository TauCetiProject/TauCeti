/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SymbolAlgebra.CentralSimple
public import TauCeti.FieldTheory.GaloisCohomology.GaloisSymbol
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Contraction
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Symbol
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

Here `μₙ^{⊗2}` is the tensor square over `ℤ` of `TauCeti.KummerCoeff K n`, the coefficients of the
Galois symbol; the contraction `kummerContraction ζ hζ` is the same map on the tensor square over
`ℤ/n` of the coefficient object `muNRep n K`
(`galRepOfModuleEquiv_kummerTensorContraction_tprod`).

## Main definitions

* `TauCeti.ClassFieldTheory.kummerTensorContraction`: the root contraction `μₙ^{⊗2} ≃+ μₙ` on the
  coefficients of the Galois symbol.
* `TauCeti.ClassFieldTheory.kummerTensorIso`: the same map as an isomorphism of discrete
  `G_K`-modules.
* `TauCeti.ClassFieldTheory.h2MuTensorToBr`: the map `H²(G_K, μₙ^{⊗2}) → Br K` attached to `ζ`.

## Main results

* `TauCeti.ClassFieldTheory.h2MuTensorToBr_injective`,
  `TauCeti.ClassFieldTheory.h2MuTensorToBr_range`: `H²(G_K, μₙ^{⊗2}) → Br K` is injective with image
  the `n`-torsion.
* `TauCeti.ClassFieldTheory.h2MuTensorToBr_cup_kummerMapCanonical`: it sends `(a) ⌣ (b)` to the
  Kummer-cup Brauer class of `(a, b)`.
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
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)

/-- The coefficient object `μₙ^{⊗2}` of the Galois symbol on `K₂(K)`. -/
local notation "μ⊗2" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2)

/-! ### The root contraction on the coefficients of the Galois symbol -/

/-- In `μₙ^{⊗2}`, the tensor `ζ ⊗ c_ζ(x ⊗ y)` is `x ⊗ y`: if `x = ζ ^ i`, both are `i • (ζ ⊗ y)`. -/
private theorem tmulPairing_generator_kummerCoeffPairing (x y : KummerCoeff K n) :
    tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)
        ((galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n)).symm (muNRepGenerator ζ hζ))
        (kummerCoeffPairing (kummerCupPairing ζ hζ) x y) =
      tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n) x y := by
  obtain ⟨i, rfl⟩ : ∃ i : ℕ,
      i • (galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n)).symm (muNRepGenerator ζ hζ) = x := by
    refine ⟨(muNRepEquivZMod ζ hζ (galRepOfModuleEquiv (ZMod n) K _ x)).val, ?_⟩
    rw [← map_nsmul, AddEquiv.symm_apply_eq, ← Nat.cast_smul_eq_nsmul (ZMod n),
      ZMod.natCast_zmod_val, muNRepEquivZMod_smul_generator]
  simp only [map_nsmul, smul_apply, kummerCoeffPairing_kummerCupPairing_generator]

/-- **The root contraction** `c_ζ : μₙ^{⊗2} ≃+ μₙ`, `ζ^i ⊗ ζ^j ↦ ζ^(i j)`, of a primitive `n`-th
root of unity `ζ ∈ K`, on the coefficients `μₙ^{⊗2}` of the Galois symbol: the lift of the pairing
`kummerCupPairing ζ hζ` read on `KummerCoeff K n`. Its inverse is `y ↦ ζ ⊗ y`. -/
def kummerTensorContraction :
    DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2 ≃+ KummerCoeff K n where
  __ := tmulLift (kummerCoeffPairing (kummerCupPairing ζ hζ))
  invFun := tmulPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)
    ((galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n)).symm (muNRepGenerator ζ hζ))
  left_inv := DFunLike.congr_fun (f := (tmulPairing _ _ _).comp (tmulLift _)) (g := .id _) <| by
    ext x
    rw [AddMonoidHom.comp_apply, tmulLift_tprod, tmulPairing_generator_kummerCoeffPairing,
      tmulPairing_apply, AddMonoidHom.id_apply]
    exact congrArg DiagonalTensorPower.tprod (FinVec.etaExpand_eq x)
  right_inv y := by simp [kummerCoeffPairing_kummerCupPairing_generator]

/-- The root contraction is the lift of the pairing of the root. -/
theorem kummerTensorContraction_apply
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) :
    kummerTensorContraction ζ hζ t = tmulLift (kummerCoeffPairing (kummerCupPairing ζ hζ)) t :=
  (rfl)

/-- The root contraction on a pure tensor is the pairing of the root. -/
@[simp]
theorem kummerTensorContraction_tprod (x : Fin 2 → KummerCoeff K n) :
    kummerTensorContraction ζ hζ (tprod x) =
      kummerCoeffPairing (kummerCupPairing ζ hζ) (x 0) (x 1) := by
  rw [kummerTensorContraction_apply, tmulLift_tprod]

/-- The inverse of the root contraction sends `y` to `ζ ⊗ y`. -/
@[simp]
theorem kummerTensorContraction_symm_apply (y : KummerCoeff K n) :
    (kummerTensorContraction ζ hζ).symm y =
      tprod ![(galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n)).symm (muNRepGenerator ζ hζ), y] :=
  tmulPairing_apply _ y

/-- **The two forms of the root contraction agree**: on pure tensors, `kummerTensorContraction ζ hζ`
is `kummerContraction ζ hζ` under the identification of `KummerCoeff K n` with `muNRep n K`. -/
theorem galRepOfModuleEquiv_kummerTensorContraction_tprod (x : Fin 2 → KummerCoeff K n) :
    galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n) (kummerTensorContraction ζ hζ (tprod x)) =
      kummerContraction ζ hζ (galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n) (x 0) ⊗ₜ
        galRepOfModuleEquiv (ZMod n) K (KummerCoeff K n) (x 1)) := by
  rw [kummerContraction_tmul, kummerTensorContraction_tprod, galRepOfModuleEquiv_kummerCoeffPairing]

/-- **The root contraction is equivariant** for the diagonal action of `G_K` on `μₙ^{⊗2}`. -/
theorem kummerTensorContraction_smul (g : AbsoluteGaloisGroup K)
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) :
    kummerTensorContraction ζ hζ (g • t) = g • kummerTensorContraction ζ hζ t := by
  rw [kummerTensorContraction_apply, kummerTensorContraction_apply,
    tmulLift_smul (kummerCoeffPairing_smul _)]

/-- **The root contraction as an isomorphism of Galois modules** `μₙ^{⊗2} ≅ μₙ`. -/
def kummerTensorIso : μ⊗2 ≅ ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n) :=
  ofDiscreteModuleIso (kummerTensorContraction ζ hζ).toIntLinearEquiv
    fun g t ↦ by rw [AddEquiv.coe_toIntLinearEquiv, kummerTensorContraction_smul]

@[simp]
theorem kummerTensorIso_hom_apply
    (t : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) 2) :
    (kummerTensorIso ζ hζ).hom t = kummerTensorContraction ζ hζ t := by
  rw [kummerTensorIso, ofDiscreteModuleIso_hom]
  exact ofDiscreteModuleMap_hom_apply _ _ t

@[simp]
theorem kummerTensorIso_inv_apply (y : KummerCoeff K n) :
    (kummerTensorIso ζ hζ).inv y = (kummerTensorContraction ζ hζ).symm y :=
  ofDiscreteModuleIso_inv_hom_apply _ _ y

/-- The root contraction of Galois modules is the coefficient map `μₙ^{⊗2} → μₙ` of the pairing of
the root. -/
theorem kummerTensorIso_hom :
    (kummerTensorIso ζ hζ).hom =
      tmulLiftHom (kummerCoeffPairing (kummerCupPairing ζ hζ)) (kummerCoeffPairing_smul _) :=
  TopRep.hom_ext <| ContIntertwiningMap.ext <| ContinuousLinearMap.ext fun t ↦
    (kummerTensorIso_hom_apply ζ hζ t).trans <| (kummerTensorContraction_apply ζ hζ t).trans
      (tmulLiftHom_hom_apply _ _ t).symm

/-! ### From `H²(G_K, μₙ^{⊗2})` to the Brauer group -/

/-- **The map `H²(G_K, μₙ^{⊗2}) → Br K` of a primitive root `ζ`**: the root contraction
`H²(G_K, μₙ^{⊗2}) → H²(G_K, μₙ)` followed by the Kummer coefficient map
`h2MuToBr n K : H²(G_K, μₙ) → Br K`. -/
def h2MuTensorToBr : continuousCohomology.{0, u, u} 2 μ⊗2 →+ Br K :=
  (h2MuToBr n K).comp <|
    ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K n)).symm.trans
      (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n))).toAddMonoidHom.comp
    ((continuousCohomologyFunctor.{0, u, u} _ _ 2).map
      (kummerTensorIso ζ hζ).hom).hom.toAddMonoidHom

/-- `h2MuTensorToBr ζ hζ` is the root contraction, followed by the comparison of the two coefficient
models of `μₙ` and by `h2MuToBr n K`. -/
theorem h2MuTensorToBr_apply (x : continuousCohomology.{0, u, u} 2 μ⊗2) :
    h2MuTensorToBr ζ hζ x = h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n)
      ((explicitH2AddEquivContinuousCohomology (AbsoluteGaloisGroup K) (KummerCoeff K n)).symm
        ((continuousCohomologyFunctor.{0, u, u} _ _ 2).map (kummerTensorIso ζ hζ).hom x))) :=
  (rfl)

/-- The root contraction induces a bijection `H²(G_K, μₙ^{⊗2}) → H²(G_K, μₙ)`. -/
private theorem bijective_map_kummerTensorIso_hom : Function.Bijective
    ((continuousCohomologyFunctor.{0, u, u} _ _ 2).map (kummerTensorIso ζ hζ).hom) :=
  ConcreteCategory.bijective_of_isIso _

/-- **The map `H²(G_K, μₙ^{⊗2}) → Br K` of a primitive root is injective.** -/
theorem h2MuTensorToBr_injective : Function.Injective (h2MuTensorToBr ζ hζ) := fun x y h ↦ by
  rw [h2MuTensorToBr_apply, h2MuTensorToBr_apply] at h
  exact (bijective_map_kummerTensorIso_hom ζ hζ).injective <| AddEquiv.injective _ <|
    AddEquiv.injective _ (h2MuToBr_injective n K hζ.neZero'.out.isUnit h)

/-- **The image of `H²(G_K, μₙ^{⊗2})` in `Br K` is the `n`-torsion.** -/
theorem h2MuTensorToBr_range (x : Br K) : (∃ y, h2MuTensorToBr ζ hζ y = x) ↔ n • x = 0 := by
  rw [← h2MuToBr_range n K hζ.neZero'.out.isUnit]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (h2MuTensorToBr_apply ζ hζ y).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n)).surjective z
    obtain ⟨z, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).symm.surjective z
    obtain ⟨y, rfl⟩ := (bijective_map_kummerTensorIso_hom ζ hζ).surjective z
    exact ⟨y, h2MuTensorToBr_apply ζ hζ y⟩

/-- **The Brauer class of a cup product of Kummer classes**: the map `H²(G_K, μₙ^{⊗2}) → Br K` of
`ζ` sends `(a) ⌣ (b)` to the Kummer-cup Brauer class `kummerBrauerClass ζ hζ a b`. -/
-- Not `@[simp]`: the simp lemma `explicitIso_kummerMap` rewrites the canonical Kummer classes in
-- the left-hand side.
theorem h2MuTensorToBr_cup_kummerMapCanonical (a b : Kˣ) :
    h2MuTensorToBr ζ hζ ((tmulTopPairing (AbsoluteGaloisGroup K) (KummerCoeff K n)).cup 1 1
        (kummerMapCanonical K n hζ.neZero'.out.isUnit a).toAdd
        (kummerMapCanonical K n hζ.neZero'.out.isUnit b).toAdd) =
      kummerBrauerClass ζ hζ a b := by
  -- both sides are the explicit cup product of the Kummer classes along the pairing of `ζ`
  rw [← galoisSymbol_degreeTwoEquiv_symm_symbol, h2MuTensorToBr_apply, kummerTensorIso_hom,
    map_tmulLiftHom_galoisSymbol_degreeTwoEquiv_symm_symbol, explicitIso_kummerMap,
    explicitIso_kummerMap, explicitAddEquiv_cup11, AddEquiv.symm_apply_apply,
    ← cup_galRepOfModuleH1Equiv, ← kummerClass_eq_galRepOfModuleH1Equiv_kummerMap,
    ← kummerClass_eq_galRepOfModuleH1Equiv_kummerMap, kummerBrauerClass_def]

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
