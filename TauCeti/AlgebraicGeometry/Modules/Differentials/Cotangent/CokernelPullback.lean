/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Pullback.OpenImmersion

/-!
# Base change of relative differentials

For a morphism `f : X ⟶ Y` of schemes over `Spec R`, the sheaf `Ω_{X/Y}` of relative
differentials is the cokernel of the cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}`; over compatible affine
opens its sections are the Kähler differentials `Ω[Γ(X, U)⁄Γ(Y, W)]`
(`cotangentCokernelSectionsEquiv`). This file proves that its formation commutes with arbitrary
base change of schemes over `Spec R`.

Let
```
X' --g--> X
|f'       |f
Y' --h--> Y
```
be a commutative square of schemes over `Spec R`. Pulling back along `g` and composing with the
cotangent map of `g` gives a morphism `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}`
(`cotangentCokernelPullbackHom`), sending the class of `d a` to the class of `d (g^* a)`. When the
square is cartesian it is an isomorphism (`cotangentCokernelPullbackIso`): on the affine opens
`g⁻¹ U ∩ f'⁻¹ W'` it is the base change isomorphism
`Γ(X', V) ⊗[Γ(X, U)] Ω[Γ(X, U)⁄Γ(Y, W)] ≃ Ω[Γ(X', V)⁄Γ(Y', W')]` of Kähler differentials along the
pushout of coordinate rings (`KaehlerDifferential.tensorKaehlerEquiv`). No flatness or finiteness
hypothesis is needed.

This complements `cotangentCokernelBaseChangeIso`, which changes the base ring `R → S` (and so
compares with `cotangentMap S f'`). Here the base ring `R` is fixed and the base `Y` changes
arbitrarily. The restriction of the base change to the fiber of `f` over an `R`-point is in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Fiber`.

## Main declarations

* `TauCeti.AlgebraicGeometry.cotangentCokernelPullbackHom`: the base change map
  `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` for a commutative square over `Spec R`;
* `TauCeti.AlgebraicGeometry.cotangentCokernelPullbackIso`: base change `g^* Ω_{X/Y} ≅ Ω_{X'/Y'}`
  for a cartesian square over `Spec R`.

## References

* The Stacks Project, *Morphisms of Schemes*, Section 29.32 (Tag 01UM): the sheaf of differentials
  of a morphism and its base change.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R]

section BaseChange

variable {R} {X Y X' Y' : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [X'.Over (Spec (.of R))] [Y'.Over (Spec (.of R))]
  {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X' ⟶ X} {h : Y' ⟶ Y}
  [f.IsOver (Spec (.of R))] [f'.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))]
  [h.IsOver (Spec (.of R))]

variable (R) in
/-- **The base change map of relative differentials.** For a commutative square
`g ≫ f = f' ≫ h` of schemes over `Spec R`, the morphism `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` induced by the
cotangent map `g^* Ω_{X/R} ⟶ Ω_{X'/R}` of `g` on cokernels: `g^*` preserves cokernels, and the
cotangent map of `g` carries the image of `g^* f^* Ω_{Y/R}` into that of `f'^* Ω_{Y'/R}`, because
`g ≫ f = f' ≫ h`. It is an isomorphism when the square is cartesian
(`isIso_cotangentCokernelPullbackHom`). -/
def cotangentCokernelPullbackHom (w : g ≫ f = f' ≫ h) :
    (Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)) ⟶
      cokernel (cotangentMap R f') :=
  (PreservesCokernel.iso (Scheme.Modules.pullback g) (cotangentMap R f)).hom ≫
    cokernel.desc _ (cotangentMap R g ≫ cokernel.π (cotangentMap R f')) (by
      have hgf : (Scheme.Modules.pullback g).map (cotangentMap R f) ≫ cotangentMap R g =
          (Scheme.Modules.pullbackComp g f).hom.app _ ≫ cotangentMap R (g ≫ f) := by
        rw [cotangentMap_comp, Iso.hom_inv_id_app_assoc]
      rw [reassoc_of% hgf, ← cotangentMap_congr R w, cotangentMap_comp]
      simp)

/-- The base change map of relative differentials is induced by the cotangent map of `g`. -/
@[reassoc (attr := simp)]
theorem pullback_map_π_comp_cotangentCokernelPullbackHom (w : g ≫ f = f' ≫ h) :
    (Scheme.Modules.pullback g).map (cokernel.π (cotangentMap R f)) ≫
        cotangentCokernelPullbackHom R w =
      cotangentMap R g ≫ cokernel.π (cotangentMap R f') := by
  rw [cotangentCokernelPullbackHom, PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]

/-- On sections over `V ≤ g⁻¹ U`, the base change map of relative differentials sends the
pulled-back class of `d a`, for `a ∈ Γ(X, U)`, to the class of `d (g.appLE U V hVU a)`. -/
@[simp]
theorem cotangentCokernelPullbackHom_app_pullbackSectionsLE (w : g ≫ f = f' ≫ h)
    (U : X.Opens) (V : X'.Opens) (hVU : V ≤ g ⁻¹ᵁ U) (a : Γ(X, U)) :
    (cotangentCokernelPullbackHom R w).app V
        (g.pullbackSectionsLE (cokernel (cotangentMap R f)) U V hVU
          ((cokernel.π (cotangentMap R f)).app U ((X.universalDerivation R).d (X := op U) a))) =
      (cokernel.π (cotangentMap R f')).app V
        ((X'.universalDerivation R).d (X := op V) (g.appLE U V hVU a)) := by
  have hn := g.pullbackSectionsLE_naturality (X.relativeDifferentials R) U V hVU
    (cokernel.π (cotangentMap R f)) ((X.universalDerivation R).d (X := op U) a)
  rw [← hn, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    pullback_map_π_comp_cotangentCokernelPullbackHom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, cotangentMap_app_pullbackSectionsLE_d]

/-- Over a cartesian square, the base change of `Ω_{X/Y}` is bijective on the sections over an
affine open `g⁻¹ U ∩ f'⁻¹ W'`, for affine opens `W` of `Y`, `W' ⊆ h⁻¹ W` of `Y'` and
`U ⊆ f⁻¹ W` of `X`. -/
private lemma bijective_cotangentCokernelPullbackHom_app (H : IsPullback g f' f h)
    {W : Y.Opens} (hW : IsAffineOpen W) {W' : Y'.Opens} (hW' : IsAffineOpen W')
    (hW'W : W' ≤ h ⁻¹ᵁ W) {U : X.Opens} (hU : IsAffineOpen U) (hUW : U ≤ f ⁻¹ᵁ W)
    (hV : IsAffineOpen (g ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W')) :
    Function.Bijective ((cotangentCokernelPullbackHom R H.w).app (g ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W')) := by
  set V := g ⁻¹ᵁ U ⊓ f' ⁻¹ᵁ W' with hV_def
  have hVU : V ≤ g ⁻¹ᵁ U := inf_le_left
  have hVW' : V ≤ f' ⁻¹ᵁ W' := inf_le_right
  -- The coordinate rings of the four affine opens form an algebra pushout.
  let : Algebra Γ(Y, W) Γ(X, U) := (f.appLE W U hUW).hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(Y', W') := (h.appLE W W' hW'W).hom.toAlgebra
  let : Algebra Γ(X, U) Γ(X', V) := (g.appLE U V hVU).hom.toAlgebra
  let : Algebra Γ(Y', W') Γ(X', V) := (f'.appLE W' V hVW').hom.toAlgebra
  let : Algebra Γ(Y, W) Γ(X', V) := (f.appLE W U hUW ≫ g.appLE U V hVU).hom.toAlgebra
  have : IsScalarTower Γ(Y, W) Γ(X, U) Γ(X', V) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(Y, W) Γ(Y', W') Γ(X', V) := .of_algebraMap_eq' <| by
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
      ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [H.w]
  have hpush : Algebra.IsPushout Γ(Y, W) Γ(Y', W') Γ(X, U) Γ(X', V) := by
    have := (isIso_pushoutSection_iff H hW'W hUW hV_def).mp
      (isIso_pushoutSection_of_isAffineOpen H hW'W hUW hV_def hW hW' hU)
    exact (CommRingCat.isPushout_iff_isPushout.mp this).symm
  -- Pulling back sections exhibits `Γ(g^* Ω_{X/Y}, V)` as a base change of `Γ(Ω_{X/Y}, U)`.
  let := Module.compHom Γ((Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)), V)
    (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(X, U) Γ(X', V)
    Γ((Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)), V)
  have hb := g.isBaseChange_pullbackSectionsLE_appLE (cokernel (cotangentMap R f)) hU hV hVU
  let eU := cotangentCokernelSectionsEquiv R f ⟨W, hW⟩ ⟨U, hU⟩ hUW
  let eV := cotangentCokernelSectionsEquiv R f' ⟨W', hW'⟩ ⟨V, hV⟩ hVW'
  let K := KaehlerDifferential.tensorKaehlerEquiv Γ(Y, W) Γ(Y', W') Γ(X, U) Γ(X', V)
  let φ := Scheme.Modules.Hom.appₗ (cotangentCokernelPullbackHom R H.w) V
  -- Under these identifications, the comparison is the base change of Kähler differentials.
  have key : φ ∘ₗ hb.equiv.toLinearMap ∘ₗ (eU.baseChange Γ(X, U) Γ(X', V)).toLinearMap =
      eV.toLinearMap ∘ₗ K.toLinearMap := by
    refine TauCeti.kaehlerBaseChange_linearMap_ext fun a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_tmul,
      IsBaseChange.equiv_tmul, one_smul, K, KaehlerDifferential.tensorKaehlerEquiv_tmul_D]
    rw [LinearMap.coe_toLinearMapOfCompHom, cotangentCokernelSectionsEquiv_D,
      cotangentCokernelSectionsEquiv_D, Scheme.Modules.Hom.appₗ_apply]
    exact cotangentCokernelPullbackHom_app_pullbackSectionsLE H.w U V hVU a
  have hcomp : Function.Bijective (φ ∘ (hb.equiv.toLinearMap ∘ₗ
      (eU.baseChange Γ(X, U) Γ(X', V)).toLinearMap)) := by
    rw [← LinearMap.coe_comp, key]
    exact (K.trans eV).bijective
  rw [← Scheme.Modules.Hom.coe_appₗ]
  exact (Function.Bijective.of_comp_iff φ
    ((eU.baseChange Γ(X, U) Γ(X', V)).trans hb.equiv).bijective).mp hcomp

variable (R) in
/-- **Relative differentials commute with base change.** For a cartesian square
`X' = X ×_Y Y'` of schemes over `Spec R`, the base change map `g^* Ω_{X/Y} ⟶ Ω_{X'/Y'}` is an
isomorphism. -/
theorem isIso_cotangentCokernelPullbackHom (H : IsPullback g f' f h) :
    IsIso (cotangentCokernelPullbackHom R H.w) := by
  have hV {W : Y.affineOpens} {U : X.affineOpens} {W' : Y'.affineOpens}
      (hUW : U.val ≤ f ⁻¹ᵁ W.val) (hW'W : W'.val ≤ h ⁻¹ᵁ W.val) :
      IsAffineOpen (g ⁻¹ᵁ U.val ⊓ f' ⁻¹ᵁ W'.val) :=
    H.isAffineOpen_preimage_inf_preimage W.property U.property W'.property hUW hW'W
  exact Scheme.Modules.Hom.isIso_of_bijective_app _ (fun p ↦ hV p.property.left p.property.right)
    H.toCommSq.iSup_preimage_inf_preimage_affineOpens_eq_top
    fun ⟨⟨W, U, W'⟩, hUW, hW'W⟩ ↦ bijective_cotangentCokernelPullbackHom_app H W.property
      W'.property hW'W U.property hUW (hV hUW hW'W)

variable (R) in
/-- **Base change of relative differentials**: for a cartesian square `X' = X ×_Y Y'` of schemes
over `Spec R`, the isomorphism `g^* Ω_{X/Y} ≅ Ω_{X'/Y'}` induced by the cotangent map of `g`. -/
def cotangentCokernelPullbackIso (H : IsPullback g f' f h) :
    (Scheme.Modules.pullback g).obj (cokernel (cotangentMap R f)) ≅
      cokernel (cotangentMap R f') :=
  haveI := isIso_cotangentCokernelPullbackHom R H
  asIso (cotangentCokernelPullbackHom R H.w)

/-- The forward map of `cotangentCokernelPullbackIso` is `cotangentCokernelPullbackHom`. -/
@[simp]
lemma cotangentCokernelPullbackIso_hom (H : IsPullback g f' f h) :
    (cotangentCokernelPullbackIso R H).hom = cotangentCokernelPullbackHom R H.w :=
  (rfl)

end BaseChange

end

end TauCeti.AlgebraicGeometry
