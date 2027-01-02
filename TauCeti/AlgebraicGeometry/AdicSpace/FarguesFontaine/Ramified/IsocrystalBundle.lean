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
element `a` of `S` with `j a = π`, for `L = S[1/a]`, by
`TauCeti.FarguesFontaine.ramifiedCoefficientHom`. If `O` is a discrete valuation ring, there are two
main cases.

* `S = O`, with trivial automorphism, and `L = E` the field of fractions of `O`.
* `S = W_π(k)` for a perfect field extension `k` of the residue field with a homomorphism `k → R` of
  algebras over the residue field, with its Frobenius, and `L = W_π(k)[1/π]`. When `k` is an
  algebraic closure of the residue field, `L` is the completion of the maximal unramified extension
  of `E`, and the finite isocrystals over `L` are the objects of the Kottwitz category.

For the standard isocrystals `D(s, r)` the convention is the usual one: for coprime `d` and `h > 0`
the bundle `𝒪(d/h)` is attached to `D(-d, h)`, the isocrystal with Frobenius
`e₀ ↦ e₁ ↦ ⋯ ↦ e_{h-1} ↦ π⁻ᵈ e₀`. For `h = 1` a section is a function `f` with `f = π⁻ᵈ φ f`, so
this is the Frobenius twist `𝒪(d)`.

## Main definitions

* `TauCeti.FarguesFontaine.ramifiedIsocrystalBundle`: the functor from finite isocrystals to sheaves
  of `𝒪_X`-modules, defined for every ring homomorphism `c : L →+* 𝒪_𝒴(𝒴)`.
* `TauCeti.FarguesFontaine.ramifiedStandardBundle`: the bundle attached to `D(-d, h)`, which is
  `𝒪(d/h)` for coprime `d` and `h > 0`.
* `TauCeti.FarguesFontaine.ramifiedStandardBundleOneIso`: `𝒪(n/1)` is the Frobenius twist `𝒪(n)`.

## Main results

* `TauCeti.FarguesFontaine.isFiniteLocallyFree_ramifiedIsocrystalBundle`: if `φ ∘ c = c ∘ σ`, as
  above, then the sheaf attached to an isocrystal is a vector bundle.
* `TauCeti.FarguesFontaine.preservesFiniteColimits_ramifiedIsocrystalBundle`,
  `TauCeti.FarguesFontaine.shortExact_map_ramifiedIsocrystalBundle`: the functor is exact, for all
  coefficients `c`.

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

/-- **The sheaf attached to an isocrystal is a vector bundle** on the Fargues–Fontaine curve, if
Frobenius acts on the coefficients through `σ`. -/
theorem isFiniteLocallyFree_ramifiedIsocrystalBundle
    (hc : ∀ x, (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤) (c x) = c (σ x))
    (D : FiniteIsocrystal.{v} σ) :
    _root_.SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (ramifiedSpaXRingSheafedSpace P hI hπ hR h).sheaf)
      ((ramifiedIsocrystalBundle P hI hπ hR h σ c).obj D) :=
  isFiniteLocallyFree_quotientIsocrystalSheaf
    (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h) hc
    (nonwanderingSet_ramifiedSpaYFrobeniusRingSheafedSpaceIso_hom_hom_base P hI hπ hR h) D

/-- **The functor from isocrystals to sheaves of modules on the curve is exact**: it carries short
exact sequences to short exact sequences. This holds for all coefficients. -/
theorem shortExact_map_ramifiedIsocrystalBundle {S : ShortComplex (FiniteIsocrystal.{v} σ)}
    (hS : S.ShortExact) : (S.map (ramifiedIsocrystalBundle P hI hπ hR h σ c)).ShortExact :=
  shortExact_map_quotientIsocrystalSheaf
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) _
      (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h))
    (nonwanderingSet_ramifiedSpaYFrobeniusRingSheafedSpaceIso_hom_hom_base P hI hπ hR h) hS

/-- **The functor from isocrystals to sheaves of modules on the curve is right exact**, for all
coefficients. That it is left exact is
`TauCeti.SheafOfModules.preservesFiniteLimits_isocrystalSheaf`. -/
theorem preservesFiniteColimits_ramifiedIsocrystalBundle :
    PreservesFiniteColimits (ramifiedIsocrystalBundle P hI hπ hR h σ c) :=
  preservesFiniteColimits_quotientIsocrystalSheaf
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) _
      (isColimitRamifiedQuotientRingSheafedSpaceCofork P hI hπ hR h))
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

/-- **`𝒪(n/1)` is the Frobenius twist `𝒪(n)`** if `φ ∘ c = c ∘ σ` and `c ϖL = π`: both consist of
the functions `f` on `𝒴` with `φ f = πⁿ f`. -/
def ramifiedStandardBundleOneIso
    (hc : ∀ x, (ramifiedPushforwardFrobenius P hI hπ hR h).hom.app (op ⊤) (c x) = c (σ x))
    (hcϖ : c ϖL = ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤) (algebraMap O (W R) π))
    (n : ℤ) :
    ramifiedStandardBundle P hI hπ hR h σ c hϖ n 1 ≅ ramifiedTwist P hI hπ hR h n :=
  equivariantHomSheafIsoEigensheaf.{v} isTerminalTop _ (Pi.basisFun L (Fin 1)).dualBasis hc
    (a' := ϖL ^ n) (by
      have hu : c (Units.mk0 ϖL hϖ).val =
          ramifiedPushforwardStructureHom P hI hπ hR h (op ⊤) (algebraMap O (W R) π) := by
        rwa [Units.val_mk0]
      simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
        sheafMap_hom_app_ramifiedSpaXUniformizer_zpow P hI hπ hR h hu n)
    (by
      rw [FiniteIsocrystal.dualFrobenius_standardBlock_dualBasis, neg_neg,
        Subsingleton.elim (finRotate 1 default) default]
      simp)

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
  -- `ramifiedStandardBundleOneIso` is by definition `equivariantHomSheafIsoEigensheaf` for the
  -- basis dual to the standard basis
  coe_equivariantHomSheafIsoEigensheaf_hom_app.{v} _ hc _ _ g

/-- The inverse of `ramifiedStandardBundleOneIso` sends a function `f` to `ℓ ↦ ℓ e₀ * f`. -/
theorem coe_ramifiedStandardBundleOneIso_inv_app_apply
    (s : (ramifiedTwist P hI hπ hR h n).val.obj U)
    (ℓ : Module.Dual L (FiniteIsocrystal.standardBlock σ hϖ (-n) 1)) :
    equivariantHomSheaf.coe.{v}
        ((ramifiedStandardBundleOneIso P hI hπ hR h hϖ hc hcϖ n).inv.val.app U s) ℓ =
      (pushforwardSheaf _).obj.coefficientHom isTerminalTop c U (ℓ (Pi.single 0 1)) *
        eigensheaf.coe.{v} s := by
  -- as above, by definition of `ramifiedStandardBundleOneIso`
  refine (coe_equivariantHomSheafIsoEigensheaf_inv_app_apply.{v} _ hc _ _ s ℓ).trans ?_
  simp

end

end StandardBundle

end TauCeti.FarguesFontaine
