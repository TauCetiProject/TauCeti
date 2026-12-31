/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Tensor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.EquivariantHom.FiniteIsocrystal
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist

/-!
# From isocrystals to vector bundles on the Fargues–Fontaine curve

Let `O`, `π`, `R` and `ϖ` be as in
`TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist`, let `q : 𝒴 ⟶ X = 𝒴 / φ^ℤ` be
the projection onto the Fargues–Fontaine curve, and let `L` be a field with an automorphism `σ` and
a ring homomorphism `c : L →+* 𝒪_𝒴(𝒴)` such that `φ ∘ c = c ∘ σ`. A finite isocrystal `D` over
`(L, σ)`, with Frobenius `Φ`, defines the sheaf of `𝒪_X`-modules obtained by descending
`𝒪_𝒴 ⊗[L] D` along `φ ⊗ Φ`: its sections over `U` are the vectors of `𝒪_𝒴(q⁻¹ U) ⊗[L] D` fixed by
`φ ⊗ Φ`. This file applies the general construction
(`TauCeti.Algebra.Category.ModuleCat.Sheaf.EquivariantHom.FiniteIsocrystal`) to the curve: the sheaf
is a vector bundle, and it depends functorially and exactly on `D`.

Coefficients `c` come from a ring homomorphism `j : S →+* W_π(R)` compatible with Frobenius and an
element `a` of `S` with `j a = π`, for `L = S[1/a]`. If `O` is a discrete valuation ring, there are
two main cases.

* `S = O`, with trivial automorphism, and `L = E` the field of fractions of `O`.
* `S = W_π(k)` for a perfect field `k` with a map `k → R`, with its Frobenius, and
  `L = W_π(k)[1/π]`. When `k` is an algebraic closure of the residue field, `L` is the completion of
  the maximal unramified extension of `E`, and the finite isocrystals over `L` are the objects of
  the Kottwitz category.

For the standard isocrystals `D(s, r)` the convention is the usual one: for coprime `d` and `h > 0`
the bundle `𝒪(d/h)` is attached to `D(-d, h)`, the isocrystal with Frobenius
`e₀ ↦ e₁ ↦ ⋯ ↦ e_{h-1} ↦ π⁻ᵈ e₀`. For `h = 1` a section is a function `f` with `f = π⁻ᵈ φ f`, so
this is the Frobenius twist `𝒪(d)`.

## Main definitions

* `TauCeti.FarguesFontaine.ramifiedCoefficientHom`: the coefficients `S[1/a] →+* 𝒪_𝒴(𝒴)`.
* `TauCeti.FarguesFontaine.ramifiedIsocrystalBundle`: the functor from finite isocrystals to sheaves
  of `𝒪_X`-modules, defined for every ring homomorphism `c : L →+* 𝒪_𝒴(𝒴)`.
* `TauCeti.FarguesFontaine.ramifiedStandardBundle`: the bundle attached to `D(-d, h)`, which is
  `𝒪(d/h)` for coprime `d` and `h > 0`.
* `TauCeti.FarguesFontaine.ramifiedStandardBundleOneIso`: `𝒪(n/1)` is the Frobenius twist `𝒪(n)`.

## Main results

As above, `φ ∘ c = c ∘ σ`.

* `TauCeti.FarguesFontaine.isFiniteLocallyFree_ramifiedIsocrystalBundle`: the sheaf attached to an
  isocrystal is a vector bundle.
* `TauCeti.FarguesFontaine.preservesFiniteColimits_ramifiedIsocrystalBundle`,
  `TauCeti.FarguesFontaine.shortExact_map_ramifiedIsocrystalBundle`: the functor is exact.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Proposition 8.2.6 and Remark 8.2.9.
-/

public section

noncomputable section

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace _root_.CategoryTheory
  _root_.CategoryTheory.Limits IsLocalRing Opposite _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.RamifiedWittVector TauCeti.SheafOfModules

universe w v

variable {O : Type w} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {R : Type v} [CommRing R] [Algebra O R] [TopologicalSpace (RamifiedWittVector π R)]
  [IsTopologicalRing (RamifiedWittVector π R)] {ϖ : R}
  (P : PairOfDefinition (RamifiedWittVector π R))
  (hI : IsAdic (Ideal.span {algebraMap O (RamifiedWittVector π R) π, teichmuller ϖ}))
  (hπ : algebraMap O R π = 0)
  (hR : Function.Bijective fun a : R ↦ a ^ Nat.card (ResidueField O))
  (h : PreAdicSpace.isSheafy (ramifiedSpaYPreAdicSpace P hI))

local notation "W" => RamifiedWittVector π

/-! ### Coefficients -/

section Coefficients

variable {S : Type*} [CommRing S] (j : S →+* RamifiedWittVector π R) {a : S}
  (ha : j a = algebraMap O (RamifiedWittVector π R) π) (L : Type*) [CommRing L] [Algebra S L]
  [IsLocalization.Away a L]

/-- The ring homomorphism from `L = S[1/a]` to the functions on `𝒴` given by a ring homomorphism
`j : S →+* W_π(R)` with `j a = π`. It exists because `π` is invertible on `𝒴`. -/
def ramifiedCoefficientHom : L →+*
    (pushforwardSheaf (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)).obj.obj (op ⊤) :=
  IsLocalization.Away.lift (S := L) a
    (g := (ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤)).comp j) <| by
      rw [RingHom.comp_apply, ha]
      exact isUnit_ramifiedPushforwardStructureHom_algebraMap_self P hI hπ hR h _

@[simp]
theorem ramifiedCoefficientHom_algebraMap (s : S) :
    ramifiedCoefficientHom P hI hπ hR h j ha L (algebraMap S L s) =
      ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤) (j s) :=
  IsLocalization.Away.lift_eq _ _ _

/-- The coefficients send the uniformizer `a` of `L` to the function `π`. -/
theorem ramifiedCoefficientHom_algebraMap_self :
    ramifiedCoefficientHom P hI hπ hR h j ha L (algebraMap S L a) =
      ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤) (algebraMap O (W R) π) := by
  rw [ramifiedCoefficientHom_algebraMap, ha]

/-- If `j` intertwines an endomorphism `τ` of `S` with the Frobenius of `W_π(R)`, then Frobenius of
`𝒴` acts on the coefficients through every extension `σ` of `τ` to `L = S[1/a]`. -/
theorem ramifiedPushforwardFrobenius_hom_app_ramifiedCoefficientHom {τ : S →+* S} {σ : L →+* L}
    (hσ : ∀ s, σ (algebraMap S L s) = algebraMap S L (τ s)) (hj : ∀ s, frobenius (j s) = j (τ s))
    (x : L) :
    (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤)
        (ramifiedCoefficientHom P hI hπ hR h j ha L x) =
      ramifiedCoefficientHom P hI hπ hR h j ha L (σ x) := by
  let f := ((ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤)).hom
  suffices f.comp (ramifiedCoefficientHom P hI hπ hR h j ha L) =
      (ramifiedCoefficientHom P hI hπ hR h j ha L).comp σ from congr($this x)
  refine IsLocalization.ringHom_ext (Submonoid.powers a) (RingHom.ext fun s ↦ ?_)
  simp only [f, RingHom.comp_apply, hσ, ramifiedCoefficientHom_algebraMap, ← hj]
  exact ramifiedPushforwardFrobenius_hom_app_ramifiedPushforwardStructureHom P hI hπ hR h _ _

end Coefficients

/-! ### The functor -/

variable {E : Type*} [CommRing E] {L : Type v} [Field L] [Algebra E L] {σ : L ≃ₐ[E] L}
  (c : L →+* (pushforwardSheaf (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)).obj.obj (op ⊤))

variable (σ) in
/-- **The functor from isocrystals to vector bundles** on the Fargues–Fontaine curve `X`, for
coefficients `c : L →+* 𝒪_𝒴(𝒴)`. The sections over `U` of the sheaf attached to `D` are the
`L`-linear maps `g : D^∨ → 𝒪_𝒴(q⁻¹ U)` with `φ ∘ g = g ∘ Φ^∨`. This is defined for every `c`. If
`φ ∘ c = c ∘ σ`, the sections are the vectors of `𝒪_𝒴(q⁻¹ U) ⊗[L] D` fixed by `φ ⊗ Φ`, described in
coordinates by `TauCeti.SheafOfModules.isocrystalSheafSectionsEquiv`, and the sheaf is a vector
bundle by `TauCeti.FarguesFontaine.isFiniteLocallyFree_ramifiedIsocrystalBundle`. -/
abbrev ramifiedIsocrystalBundle : FiniteIsocrystal.{v} σ ⥤ _root_.SheafOfModules.{v} (ringCatSheaf
    (ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf) :=
  quotientIsocrystalSheaf σ (PreAdicSpace.toCyclicQuotientRingSheafedSpaceHom_condition
    (isColimitRamifiedQuotientPresheafedCofork P hI hπ hR) h _) c

section Bundle

variable {c}
  (hc : ∀ x, (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤) (c x) = c (σ x))
include hc

/-- **The sheaf attached to an isocrystal is a vector bundle** on the Fargues–Fontaine curve, if
Frobenius acts on the coefficients through `σ`. -/
theorem isFiniteLocallyFree_ramifiedIsocrystalBundle (D : FiniteIsocrystal.{v} σ) :
    _root_.SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf)
      ((ramifiedIsocrystalBundle P hI hπ hR h σ c).obj D) :=
  isFiniteLocallyFree_quotientIsocrystalSheaf
    (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h) hc
    (nonwanderingSet_ramifiedSpaYFrobeniusRingSheafedSpaceIso_hom_hom_base P hI hπ hR h) D

/-- **The functor from isocrystals to vector bundles on the curve is exact**, if Frobenius acts on
the coefficients through `σ`: it carries short exact sequences to short exact sequences. -/
theorem shortExact_map_ramifiedIsocrystalBundle {S : ShortComplex (FiniteIsocrystal.{v} σ)}
    (hS : S.ShortExact) : (S.map (ramifiedIsocrystalBundle P hI hπ hR h σ c)).ShortExact :=
  shortExact_map_quotientIsocrystalSheaf
    (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h) hc
    (nonwanderingSet_ramifiedSpaYFrobeniusRingSheafedSpaceIso_hom_hom_base P hI hπ hR h) hS

/-- **The functor from isocrystals to vector bundles on the curve is right exact**, if Frobenius
acts on the coefficients through `σ`. That it is left exact, for all coefficients, is
`TauCeti.SheafOfModules.preservesFiniteLimits_isocrystalSheaf`. -/
theorem preservesFiniteColimits_ramifiedIsocrystalBundle :
    PreservesFiniteColimits (ramifiedIsocrystalBundle P hI hπ hR h σ c) :=
  preservesFiniteColimits_quotientIsocrystalSheaf
    (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h) hc
    (nonwanderingSet_ramifiedSpaYFrobeniusRingSheafedSpaceIso_hom_hom_base P hI hπ hR h)

end Bundle

/-! ### The standard bundles -/

section StandardBundle

variable {ϖL : L} (hϖ : ϖL ≠ 0)

variable (σ) in
/-- **The standard bundles** on the Fargues–Fontaine curve: the sheaf attached to the standard
isocrystal `D(-d, h)`, with Frobenius `e₀ ↦ e₁ ↦ ⋯ ↦ e_{h-1} ↦ ϖL⁻ᵈ e₀`. The rank `h` is the
argument `r`. If `φ ∘ c = c ∘ σ` and `c ϖL = π`, this is the bundle `𝒪(d/h)` for coprime `d` and
`h > 0`. The definition makes sense for all `c`, `d` and `h` and every nonzero `ϖL ∈ L`. -/
abbrev ramifiedStandardBundle (d : ℤ) (r : ℕ) : _root_.SheafOfModules.{v} (ringCatSheaf
    (ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf) :=
  (ramifiedIsocrystalBundle P hI hπ hR h σ c).obj (.standardBlock σ hϖ (-d) r)

variable {c}

include hϖ in
/-- The pullback of `πⁿ` to `𝒴` is `πⁿ`. -/
private theorem sheafMap_hom_app_ramifiedSpaXUniformizer_zpow
    (hcϖ : c ϖL = ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤) (algebraMap O (W R) π))
    (n : ℤ) :
    (sheafMap (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)).hom.app (op ⊤)
      (ramifiedSpaXUniformizer P hI hπ hR h ^ n).val = c (ϖL ^ n) := by
  let f := ((sheafMap (ramifiedQuotientRingSheafedSpaceHom P hI hπ hR h)).hom.app (op ⊤)).hom
  have hu : Units.map f.toMonoidHom (ramifiedSpaXUniformizer P hI hπ hR h) =
      Units.map c.toMonoidHom (Units.mk0 ϖL hϖ) := Units.ext <| by
    refine Eq.trans ?_ hcϖ.symm
    rw [← sheafMap_hom_app_ramifiedSpaXUniformizer]
    -- restriction from `X` to `X` is the identity
    exact congr(f ($(((ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf.obj.map_id _).symm) _))
  have hun := congr(($hu ^ n).val)
  simp only [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hun
  -- the monoid homomorphisms underlying `f` and `c` are `f` and `c` on elements, by definition
  exact hun

/-- **`𝒪(n/1)` is the Frobenius twist `𝒪(n)`** if `φ ∘ c = c ∘ σ` and `c ϖL = π`: both consist of
the functions `f` on `𝒴` with `φ f = πⁿ f`. -/
def ramifiedStandardBundleOneIso
    (hc : ∀ x, (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤) (c x) = c (σ x))
    (hcϖ : c ϖL = ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤) (algebraMap O (W R) π))
    (n : ℤ) :
    ramifiedStandardBundle P hI hπ hR h σ c hϖ n 1 ≅ ramifiedTwist P hI hπ hR h n :=
  equivariantHomSheafIsoEigensheaf.{v} isTerminalTop _ (Pi.basisFun L (Fin 1)).dualBasis hc
    (sheafMap_hom_app_ramifiedSpaXUniformizer_zpow (hϖ := hϖ) P hI hπ hR h hcϖ n)
    (by rw [FiniteIsocrystal.dualFrobenius_standardBlock_one, neg_neg])

section

variable (hc : ∀ x, (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤) (c x) = c (σ x))
  (hcϖ : c ϖL = ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤)
    (algebraMap O (RamifiedWittVector π R) π))
  (n : ℤ) {U : (Opens (ramifiedSpaXRingSheafedSpace P hI hπ hR h))ᵒᵖ}

/-- `ramifiedStandardBundleOneIso` evaluates a section at the coordinate function of `D(-n, 1)`. -/
theorem coe_ramifiedStandardBundleOneIso_hom_app
    (g : (ramifiedStandardBundle P hI hπ hR h σ c hϖ n 1).val.obj U) :
    eigensheaf.coe.{v} ((ramifiedStandardBundleOneIso P hI hπ hR h hϖ hc hcϖ n).hom.val.app U g) =
      equivariantHomSheaf.coe.{v} g ((Pi.basisFun L (Fin 1)).dualBasis default) :=
  coe_equivariantHomSheafIsoEigensheaf_hom_app.{v} _ hc _ _ g

/-- The inverse of `ramifiedStandardBundleOneIso` sends a function `f` to `ℓ ↦ ℓ e₀ * f`. -/
theorem coe_ramifiedStandardBundleOneIso_inv_app_apply
    (s : (ramifiedTwist P hI hπ hR h n).val.obj U)
    (ℓ : Module.Dual L (FiniteIsocrystal.standardBlock σ hϖ (-n) 1)) :
    equivariantHomSheaf.coe.{v}
        ((ramifiedStandardBundleOneIso P hI hπ hR h hϖ hc hcϖ n).inv.val.app U s) ℓ =
      coefficientHom isTerminalTop c U (ℓ (Pi.single 0 1)) * eigensheaf.coe.{v} s := by
  refine (coe_equivariantHomSheafIsoEigensheaf_inv_app_apply.{v} _ hc _ _ s ℓ).trans ?_
  simp

end

end StandardBundle

end TauCeti.FarguesFontaine
