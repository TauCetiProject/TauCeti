/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.CyclicQuotient
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Zpow
public import TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.PreAdicSpace

/-!
# The Frobenius twists `𝒪(n)` on the adic Fargues–Fontaine curve

Let `𝒴 = D(p) ∩ D([ϖ]) ⊆ Spa(𝕎 R, 𝕎 R)` and let `q : 𝒴 → 𝒳 = 𝒴 / φ^ℤ` be the projection to the
adic Fargues–Fontaine curve, both formed with the coefficient field `ℚ_p`. For an integer `n` the
twist `𝒪(n)` is the sheaf of `𝒪_𝒳`-modules whose sections over an open `U ⊆ 𝒳` are the functions
`f ∈ 𝒪_𝒴(q⁻¹ U)` with

```text
φ f = pⁿ f.
```

It is the descent to `𝒳` of the free module of rank one on `𝒴` with the Frobenius `p⁻ⁿ φ`: the
descended sections are those fixed by `p⁻ⁿ φ`. So a section of `𝒪(1)` is multiplied by `p` under
Frobenius, although the Frobenius of the descended module carries the multiplier `p⁻¹`.

The file proves that `𝒪(n)` is invertible, that `𝒪(0)` is the structure sheaf, that multiplication
of functions is an isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, and that the dual of `𝒪(n)` is `𝒪(-n)`.
All of this is the general theory of eigensheaves on quotients by an automorphism
(`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.CyclicQuotient`) and of eigensheaves for the
integer powers of a unit (`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Zpow`), applied to the
invertible function `p` on `𝒳`. Its input is that locally on `𝒳` there is an invertible function `u`
on `𝒴` with `φ u = pⁿ u`: over the image `q V` of an open `V ⊆ 𝒴` meeting none of its nontrivial
Frobenius translates, `u` is `p⁻ᵏⁿ` on `φ⁻ᵏ V`. For the same reason `𝒪(n)(q V)` is `𝒪_𝒴(V)`, by
restriction. The twists on the curve for ramified Witt vectors are in
`TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist`.

The sheaf condition on `𝒪_𝒴` is a hypothesis; `TauCeti.FarguesFontaine.isSheaf_spaYPresheaf` proves
it when `R` is the ring of integers of a valuation on a field.

## Main definitions

* `TauCeti.FarguesFontaine.twist`: the sheaf of `𝒪_𝒳`-modules `𝒪(n)`.
* `TauCeti.FarguesFontaine.twistZeroIso`: `𝒪_𝒳 ≅ 𝒪(0)`.
* `TauCeti.FarguesFontaine.twistTensorIso`: `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`, the multiplication of
  functions by `TauCeti.SheafOfModules.coe_zpowEigensheafTensorIso_hom_app_forget_μ_app_tmul`.
* `TauCeti.FarguesFontaine.twistTensorNegIso`: `𝒪(n) ⊗ 𝒪(-n) ≅ 𝒪_𝒳`.
* `TauCeti.FarguesFontaine.twistDualIso`: the dual of `𝒪(n)` is `𝒪(-n)`.
* `TauCeti.FarguesFontaine.twistRestrict`: restriction of sections of `𝒪(n)` to functions on opens
  of `𝒴`.

## Main results

* `TauCeti.FarguesFontaine.isEigensection_primeUnit_zpow_iff`, with versions for `n` and `-n`
  where `n` is a natural number: the equation `φ f = pⁿ f` defining the sections of `𝒪(n)`.
* `TauCeti.FarguesFontaine.isInvertible_twist`: `𝒪(n)` is an invertible sheaf of modules.
* `TauCeti.FarguesFontaine.bijective_twistRestrict`: `𝒪(n)(q V) → 𝒪_𝒴(V)` is bijective when `V`
  meets none of its nontrivial Frobenius translates.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), Proposition 8.2.6.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Arizona Winter School 2017 notes, §3.1.
-/

public section

noncomputable section

universe v

namespace TauCeti.FarguesFontaine

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace CategoryTheory CategoryTheory.Limits
  MonoidalCategory Opposite
open _root_.TopologicalSpace Topology
open TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.SheafOfModules _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type v} [CommRing R] [TopologicalSpace (WittVector p R)]
  [IsTopologicalRing (WittVector p R)] [CharP R p] [PerfectRing R p] {ϖ : R}
  (P : PairOfDefinition (WittVector p R))
  (hI : IsAdic (Ideal.span {(p : WittVector p R), teichmuller p ϖ}))
  (h : (spaYPresheaf P ϖ).IsSheaf)

/-! ### Frobenius on `q_* 𝒪_𝒴` -/

/-- The endomorphism of `q_* 𝒪_𝒴` given by Frobenius of `𝒴`. -/
abbrev pushforwardFrobenius :
    pushforwardSheaf (quotientRingSheafedSpaceHom P hI h) ⟶
      pushforwardSheaf (quotientRingSheafedSpaceHom P hI h) :=
  -- the invariance of `q` is stated for the right-hand side of the definitional equality
  -- `spaYFrobeniusRingSheafedSpaceIso_hom_hom`
  pushforwardSheafEnd (φ := (spaYFrobeniusRingSheafedSpaceIso P hI h).hom)
    (PreAdicSpace.comp_toCyclicQuotientRingSheafedSpaceHom_hom
      (isColimitQuotientPresheafedCofork P hI) h _)

/-- On sections, `pushforwardFrobenius` is Frobenius of the presheaf `q_* 𝒪_𝒴` of topological
rings. -/
theorem pushforwardFrobenius_hom_app_apply {U : (Opens (spaXRingSheafedSpace P hI h))ᵒᵖ}
    (s : (pushforwardSheaf (quotientRingSheafedSpaceHom P hI h)).obj.obj U) :
    (pushforwardFrobenius P hI h).hom.app U s =
      ((pushforwardSpaYPresheafFrobenius P hI).app U).hom.val s := by
  refine (congr($(pushforwardSheafEnd_hom_app
    (φ := (spaYFrobeniusRingSheafedSpaceIso P hI h).hom)
    (PreAdicSpace.comp_toCyclicQuotientRingSheafedSpaceHom_hom
      (isColimitQuotientPresheafedCofork P hI) h _) U) s)).trans ?_
  have hU := PresheafedSpace.map_base_obj_le_of_comp_eq
    ((Category.id_comp _).trans (spaYFrobenius_toHom_comp_quotientPresheafedHom P hI).symm) U.unop
  refine Eq.trans ?_ congr(($((pushforwardSpaYPresheafFrobenius_app_eq_appLE P hI U.unop hU).trans
    (PresheafedSpace.Hom.appLE_def ..))).hom.val s).symm
  rw [PresheafedSpace.Hom.appLE_def]
  -- by `spaYFrobeniusRingSheafedSpaceIso_hom_hom` both sides are by definition the map on sections
  -- of `spaYFrobenius`, with the topology forgotten, followed by restriction to `q⁻¹ U`
  rfl

/-- On sections, the pullback of functions from `𝒳` to `𝒴` is the inclusion `spaXPresheafι` of the
Frobenius-invariant sections. -/
theorem sheafMap_quotientRingSheafedSpaceHom_hom_app_eq_spaXPresheafι
    {U : (Opens (spaXRingSheafedSpace P hI h))ᵒᵖ}
    (r : (spaXRingSheafedSpace P hI h).sheaf.obj.obj U) :
    (sheafMap (quotientRingSheafedSpaceHom P hI h)).hom.app U r =
      ((spaXPresheafι P hI).app U).hom.val r :=
  -- the map on sections of `q` is by definition `spaXPresheafι`
  congr($(sheafMap_hom_app _ U) r)

/-- **The functions on `𝒳` are the Frobenius-invariant functions on `𝒴`**: `𝒪_𝒳` is the fixed
subsheaf of Frobenius on `q_* 𝒪_𝒴`. -/
theorem isFixedSubsheaf_pushforwardFrobenius :
    IsFixedSubsheaf (sheafMap (quotientRingSheafedSpaceHom P hI h))
      (pushforwardFrobenius P hI h) :=
  isFixedSubsheaf_sheafMap (isColimitQuotientRingSheafedSpaceCofork P hI h)

/-! ### The twists -/

/-- The prime `p` as a unit of the ring of global functions on `𝒳`. -/
def primeUnit : ((spaXRingSheafedSpace P hI h).sheaf.obj.obj (op ⊤))ˣ :=
  -- the functions on the ringed space `𝒳` are by definition the sections of `spaXPresheaf`
  (show IsUnit (p : (spaXRingSheafedSpace P hI h).sheaf.obj.obj (op ⊤)) from
    isUnit_natCast_p_spaX (P := P) hI ⊤).unit

@[simp]
theorem coe_primeUnit :
    (primeUnit P hI h : (spaXRingSheafedSpace P hI h).sheaf.obj.obj (op ⊤)) = p :=
  (rfl)

/-- **The Frobenius twist `𝒪(n)`** on the adic Fargues–Fontaine curve: the sheaf of `𝒪_𝒳`-modules
whose sections over `U` are the functions `f ∈ 𝒪_𝒴(q⁻¹ U)` with `φ f = pⁿ f`. -/
abbrev twist (n : ℤ) :
    _root_.SheafOfModules.{v} (ringCatSheaf (spaXRingSheafedSpace P hI h).sheaf) :=
  zpowEigensheaf.{v} (isFixedSubsheaf_pushforwardFrobenius P hI h).comp_eq isTerminalTop
    (primeUnit P hI h) n

section Sections

variable {P hI h} {U : (Opens (spaXRingSheafedSpace P hI h))ᵒᵖ}
  {s : (pushforwardSheaf (quotientRingSheafedSpaceHom P hI h)).obj.obj U}

/-- The prime `p` is an invertible section of `q_* 𝒪_𝒴`. -/
theorem isUnit_natCast_p_pushforwardSheaf_quotientRingSheafedSpaceHom
    (U : (Opens (spaXRingSheafedSpace P hI h))ᵒᵖ) :
    IsUnit (p : (pushforwardSheaf (quotientRingSheafedSpaceHom P hI h)).obj.obj U) :=
  -- the sections of `q_* 𝒪_𝒴` over `U` are by definition those of `spaYPresheaf` over `q⁻¹ U`
  isUnit_natCast_p_spaY (P := P) hI
    ((Opens.map (quotientRingSheafedSpaceHom P hI h).hom.base).obj U.unop)

/-- The pullback of `p` to `q_* 𝒪_𝒴` over `U` is `p`. -/
private theorem sheafMap_hom_app_primeUnit
    (U : (Opens (spaXRingSheafedSpace P hI h))ᵒᵖ) :
    (sheafMap (quotientRingSheafedSpaceHom P hI h)).hom.app U
      ((spaXRingSheafedSpace P hI h).sheaf.obj.map (isTerminalTop.from U.unop).op
        (primeUnit P hI h).val) = p := by
  rw [coe_primeUnit, map_natCast, map_natCast]

/-- **The sections of `𝒪(n)`** are the functions `f` with `φ f = pⁿ f`. -/
theorem isEigensection_primeUnit_zpow_iff {n : ℤ} :
    IsEigensection (sheafMap (quotientRingSheafedSpaceHom P hI h))
        (pushforwardFrobenius P hI h)
        isTerminalTop (primeUnit P hI h ^ n).val s ↔
      (pushforwardFrobenius P hI h).hom.app U s =
        ((isUnit_natCast_p_pushforwardSheaf_quotientRingSheafedSpaceHom U).unit ^ n).val * s :=
  isEigensection_zpow_iff ((IsUnit.unit_spec _).trans (sheafMap_hom_app_primeUnit U).symm)

/-- For a natural number `n` the sections of `𝒪(n)` are the functions `f` with `φ f = pⁿ f`. In
particular those of `𝒪(1)` are multiplied by `p`, not by its inverse. -/
theorem isEigensection_primeUnit_zpow_natCast_iff {n : ℕ} :
    IsEigensection (sheafMap (quotientRingSheafedSpaceHom P hI h))
        (pushforwardFrobenius P hI h)
        isTerminalTop (primeUnit P hI h ^ (n : ℤ)).val s ↔
      (pushforwardFrobenius P hI h).hom.app U s = (p : _) ^ n * s := by
  rw [isEigensection_zpow_natCast_iff, sheafMap_hom_app_primeUnit]

/-- For a natural number `n` the sections of `𝒪(-n)` are the functions `f` with `pⁿ φ f = f`. -/
theorem isEigensection_primeUnit_zpow_neg_natCast_iff {n : ℕ} :
    IsEigensection (sheafMap (quotientRingSheafedSpaceHom P hI h))
        (pushforwardFrobenius P hI h)
        isTerminalTop (primeUnit P hI h ^ (-n : ℤ)).val s ↔
      (p : (pushforwardSheaf (quotientRingSheafedSpaceHom P hI h)).obj.obj U) ^ n *
        (pushforwardFrobenius P hI h).hom.app U s = s := by
  rw [isEigensection_zpow_neg_natCast_iff, sheafMap_hom_app_primeUnit]

end Sections

/-! ### Invertibility -/

/-- **Local eigenunits.** For every invertible global function `c` on `𝒳` there are, locally on `𝒳`,
invertible functions `u` on `𝒴` with `φ u = c u`. -/
theorem hasLocalEigenunits_pushforwardFrobenius
    (c : ((spaXRingSheafedSpace P hI h).sheaf.obj.obj (op ⊤))ˣ) :
    HasLocalEigenunits (sheafMap (quotientRingSheafedSpaceHom P hI h))
      (pushforwardFrobenius P hI h)
      isTerminalTop c.val :=
  hasLocalEigenunits_sheafMap (φ := (spaYFrobeniusRingSheafedSpaceIso P hI h).hom)
    (isColimitCoforkMapOfIsColimit (PresheafedSpace.forget _) _
      (isColimitQuotientRingSheafedSpaceCofork P hI h))
    -- on points, `spaYFrobeniusRingSheafedSpaceIso` is `spaYFrobenius` by definition
    (nonwanderingSet_spaYFrobenius_base P hI)
    (c.isUnit.map ((sheafMap (quotientRingSheafedSpaceHom P hI h)).hom.app _).hom)

/-- **`𝒪(n)` is an invertible sheaf** of `𝒪_𝒳`-modules. -/
instance isInvertible_twist (n : ℤ) : SheafOfModules.IsInvertible.{v} (twist P hI h n) :=
  isInvertible_eigensheaf.{v} (isFixedSubsheaf_pushforwardFrobenius P hI h)
    (hasLocalEigenunits_pushforwardFrobenius P hI h _)

/-! ### The zero twist, tensor products and duals -/

/-- **The zero twist** is the structure sheaf: `𝒪_𝒳 ≅ 𝒪(0)`. -/
abbrev twistZeroIso :
    _root_.SheafOfModules.unit.{v} (ringCatSheaf (spaXRingSheafedSpace P hI h).sheaf) ≅
      twist P hI h 0 :=
  zpowEigensheafZeroIso.{v} (isFixedSubsheaf_pushforwardFrobenius P hI h) _ _

/-- **Twists add under tensor products**: multiplication of functions is an isomorphism
`𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)`. -/
abbrev twistTensorIso (m n : ℤ) : twist P hI h m ⊗ twist P hI h n ≅ twist P hI h (m + n) :=
  zpowEigensheafTensorIso.{v} (isFixedSubsheaf_pushforwardFrobenius P hI h)
    (hasLocalEigenunits_pushforwardFrobenius P hI h (primeUnit P hI h)) m n

/-- Multiplication of functions is an isomorphism of `𝒪(n) ⊗ 𝒪(-n)` with the structure sheaf. -/
abbrev twistTensorNegIso (n : ℤ) : twist P hI h n ⊗ twist P hI h (-n) ≅
    _root_.SheafOfModules.unit.{v} (ringCatSheaf (spaXRingSheafedSpace P hI h).sheaf) :=
  zpowEigensheafTensorNegIso.{v} (isFixedSubsheaf_pushforwardFrobenius P hI h)
    (hasLocalEigenunits_pushforwardFrobenius P hI h (primeUnit P hI h)) n

/-- **The dual of `𝒪(n)` is `𝒪(-n)`.** -/
abbrev twistDualIso (n : ℤ) : (twist P hI h n).dual ≅ twist P hI h (-n) :=
  zpowEigensheafDualIso.{v} (isFixedSubsheaf_pushforwardFrobenius P hI h)
    (hasLocalEigenunits_pushforwardFrobenius P hI h (primeUnit P hI h)) n

/-! ### Restriction to opens of `𝒴` -/

variable {U : Opens (spaXRingSheafedSpace P hI h)} {V : Opens (spaYRingSheafedSpace P hI h)}

/-- **Restriction of sections of `𝒪(n)` to an open `V ⊆ 𝒴`** lying over an open `U ⊆ 𝒳`. It is
semilinear over the pullback of functions `𝒪_𝒳(U) → 𝒪_𝒴(V)`. -/
abbrev twistRestrict (n : ℤ)
    (hVU : V ≤ (Opens.map (quotientRingSheafedSpaceHom P hI h).hom.base).obj U) :
    (twist P hI h n).val.obj (op U)
      →ₛₗ[((quotientRingSheafedSpaceHom P hI h).hom.appLE U V hVU).hom]
      (spaYRingSheafedSpace P hI h).presheaf.obj (op V) :=
  eigensheafRestrict _ _ hVU

/-- **Local triviality of `𝒪(n)` on opens of `𝒴`**: when `V ⊆ 𝒴` meets none of its nontrivial
integer Frobenius translates and `U = q(V)` is its image in `𝒳`, restriction `𝒪(n)(U) → 𝒪_𝒴(V)` is
bijective. -/
theorem bijective_twistRestrict (n : ℤ)
    (hV : ∀ k : ℤ, k ≠ 0 → Disjoint (⇑(frobeniusHomeomorph hI ^ k) ⁻¹' (SetLike.coe V))
      (SetLike.coe V))
    (hVU : V ≤ (Opens.map (quotientRingSheafedSpaceHom P hI h).hom.base).obj U)
    (hU : (U : Set (spaXRingSheafedSpace P hI h)) ⊆
      (quotientRingSheafedSpaceHom P hI h).hom.base '' V) :
    Function.Bijective (twistRestrict P hI h n hVU) :=
  bijective_eigensheafRestrict (φ := (spaYFrobeniusRingSheafedSpaceIso P hI h).hom)
    -- on points, `spaYFrobeniusRingSheafedSpaceIso` is `spaYFrobenius` by definition
    (spaYFrobenius_base P hI)
    ((frobeniusHomeomorph hI).isWanderingOpen_iff_forall_disjoint_preimage_zpow.mpr
      ⟨V.isOpen, hV⟩) hVU
    -- the fibres of the projection are the Frobenius orbits
    ((Equiv.Perm.preimage_eq_iUnion_preimage_zpow (frobeniusHomeomorph hI).toEquiv
      (fun v w ↦ (quotientMap_eq_iff hI v w).trans
        (exists_congr fun n ↦ by rw [Homeomorph.coe_zpow])) hVU hU).trans
          (Set.iUnion_congr fun k ↦
            congrArg (· ⁻¹' _) ((frobeniusHomeomorph hI).coe_zpow k).symm))
    (((Units.isUnit _).map (CommRingCat.Hom.hom _)).map (CommRingCat.Hom.hom _))

end TauCeti.FarguesFontaine
