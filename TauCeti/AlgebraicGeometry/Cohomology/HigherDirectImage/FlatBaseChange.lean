/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Comp
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-!
# Flat base change for higher direct images

Consider a cartesian square of schemes

```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```

with `f` quasi-compact and quasi-separated and `g` flat. This file proves that for every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`TauCeti.AlgebraicGeometry.higherDirectImageBaseChange : g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an
isomorphism (`CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`). No hypothesis on
`Y` or `Y'` is needed.

A morphism of sheaves is an isomorphism once it is bijective on the sections over the members of a
basis of opens. The affine opens `V` of `Y'` whose image lies in an affine open `U` of `Y` form a
basis, so it suffices to show that the map is bijective on the sections over such a `V`. Write
`A = Γ(Y, U)`, `B = Γ(Y', V)`, and `X_U = f⁻¹ U` and `W = f'⁻¹ V` for the open subschemes, so that
`W ⟶ X_U`, the restriction of `g'`, is the base change of `X_U` along the flat
`Spec B ⟶ Spec A`. On the source, the sections of `g^* R^q f_* M` over `V` are
`B ⊗_A Γ(U, R^q f_* M)` (`Scheme.Hom.isBaseChange_pullbackSectionsLE`), and
`Γ(U, R^q f_* M) = H^q(f⁻¹ U, M) = H^q(X_U, M|_{X_U})`, `A`-linearly
(`Scheme.Hom.higherDirectImageSectionsAddEquiv`, `Scheme.Opens.cohomologyOnPullbackι` and
`Scheme.Hom.cohomologyOnPullbackι_higherDirectImageSectionsAddEquiv_symm_smul`). On the target,
the sections of `R^q f'_* g'^* M` over `V` are `H^q(W, g'^* M)`, which maps injectively and
`B`-linearly into the cohomology of the open subscheme `W` with coefficients in the restriction of
`g'^* M`. Composed with this embedding, the base change map is pullback on cohomology along
`W ⟶ X_U` (`higherDirectImageBaseChange_app_app_pullbackSectionsLE_sectionsAddEquiv` and
`Scheme.Hom.cohomologyOnPullback_cohomologyOnRes_cohomologyOnPullback_ι`), extended `B`-linearly,
which is the flat base change isomorphism `B ⊗_A H^q(X_U, M|_{X_U}) ≅ H^q(W, M|_W)` of
`TauCeti.AlgebraicGeometry.bijective_cohomologyOnBaseChange`.

## Main declarations

* `CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app`: **flat base change**, the base
  change map `g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism for a cartesian square with
  flat `g`, quasi-compact quasi-separated `f` and quasi-coherent `M`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition III.9.3.
* [The Stacks Project, Lemma 30.5.2](https://stacks.math.columbia.edu/tag/02KH).
* The base change map over an arbitrary base, on which the statement here rests, follows the
  approach of the Tau Ceti pull request
  [#45755](https://github.com/TauCetiProject/TauCeti/pull/45755) by Axel Delaval, Jie Xu and
  Shitan Xu (see `TauCeti.AlgebraicGeometry.higherDirectImageBaseChange`).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

open Scheme.Modules Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The affine-open comparison for higher direct image base change. Here `U ⊆ Y` and
`V ⊆ Y'` are affine opens with `V` lying over `U`. The coefficient sheaf on `f⁻¹ U`
is the restriction of `M`, and `f'⁻¹ V` is its base change along the induced ring map. -/
@[expose]
def bijectiveCohomologyOnBaseChangeOfAffineOpens
    (H : IsPullback g' f' f g) (q : ℕ) (M : X.Modules)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) : Prop :=
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V hVU).hom.toAlgebra
  let : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(Y, U))) :=
    ⟨f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom⟩
  let : (f' ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(Y', V))) :=
    ⟨f'.resLE V (f' ⁻¹ᵁ V) le_rfl ≫ hV.isoSpec.hom⟩
  have hle := (f'.preimage_mono hVU).trans (preimage_preimage_eq_of_comp_eq H.w U).le
  Function.Bijective (cohomologyOnBaseChange (H.isPullback_resLE_preimage hU hV hVU hle)
    ((pullback (f ⁻¹ᵁ U).ι).obj M) q ⊤)

variable (H : IsPullback g' f' f g) (q : ℕ) [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent]

/-- The affine cohomology comparison implies bijectivity on sections of the higher direct image
base change map. -/
private theorem bijective_higherDirectImageBaseChange_app_app {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (hBC : bijectiveCohomologyOnBaseChangeOfAffineOpens H q M hU hV hVU) :
    Function.Bijective (((higherDirectImageBaseChange H.w q).app M).app V) := by
  -- Outline: identify the source with `Γ(Y', V) ⊗ H^q(f⁻¹ U, M)` and embed the target in the
  -- cohomology of `f'⁻¹ V`; the composite is the base change map of the open subscheme
  -- `f⁻¹ U` over `Spec Γ(Y, U)` (`hcomm`), which is bijective.
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  have hle : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U :=
    (f'.preimage_mono hVU).trans (preimage_preimage_eq_of_comp_eq H.w U).le
  let N := (f.higherDirectImage q).obj M
  let φ := (higherDirectImageBaseChange H.w q).app M
  -- `f'⁻¹ V ⟶ f⁻¹ U` is the base change of `f⁻¹ U` along `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`.
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V hVU).hom.toAlgebra
  let : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(Y, U))) :=
    ⟨f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom⟩
  let : (f' ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(Y', V))) :=
    ⟨f'.resLE V (f' ⁻¹ᵁ V) le_rfl ≫ hV.isoSpec.hom⟩
  have H₀ : IsPullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) hle)
      ((f' ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(Y', V))) ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(Y, U)))
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(Y', V)))) :=
    H.isPullback_resLE_preimage hU hV hVU hle
  -- The source: sections of `g^* N` over `V` are `Γ(Y', V) ⊗ Γ(U, N)`.
  let : Module Γ(Y, U) Γ((pullback g).obj N, V) := Module.compHom _ (algebraMap Γ(Y, U) Γ(Y', V))
  have : IsScalarTower Γ(Y, U) Γ(Y', V) Γ((pullback g).obj N, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let ψ₀ : Γ(N, U) →ₗ[Γ(Y, U)] Γ((pullback g).obj N, V) :=
    { toFun := g.pullbackSectionsLE N U V hVU
      map_add' := map_add _
      map_smul' := (g.pullbackSectionsLE N U V hVU).map_smulₛₗ }
  have hψ₀ : IsBaseChange Γ(Y', V) ψ₀ :=
    g.isBaseChange_pullbackSectionsLE N hU hV hVU (fun _ ↦ rfl) ψ₀ (fun _ ↦ rfl)
  let φV : Γ((pullback g).obj N, V) →ₗ[Γ(Y', V)]
      Γ((f'.higherDirectImage q).obj ((pullback g').obj M), V) :=
    φ.appₗ V
  -- Sections of higher direct images over `U` and `V` are cohomology of the open subschemes.
  let e := f.higherDirectImageSectionsLinearEquiv M q hU
  let κ := f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV
  -- Through `e` and `κ`, the base change map is the base change map on the cohomology of
  -- `f⁻¹ U`, up to the bijective `Γ(Y', V)`-linear transport of coefficients.
  have hcomm (z : Γ(Y', V) ⊗[Γ(Y, U)] Γ(N, U)) :
      κ (φV (hψ₀.equiv z)) =
        g'.cohomologyResLETransport M q hle (cohomologyOnBaseChange H₀ _ q ⊤
          (LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _ e z)) := by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a s =>
      obtain ⟨c, rfl⟩ := (f.higherDirectImageSectionsAddEquiv M q hU).surjective s
      rw [IsBaseChange.equiv_tmul, LinearMap.map_smul, LinearEquiv.map_smul,
        LinearEquiv.baseChange_tmul, cohomologyOnBaseChange_tmul, cohomologyResLETransport_smul,
        higherDirectImageSectionsLinearEquiv_higherDirectImageSectionsAddEquiv]
      exact congrArg (a • ·) ((congrArg κ (φ.appₗ_apply V _)).trans
        (higherDirectImageSectionsLinearEquiv_higherDirectImageBaseChange_app_app H.w q M hU hV hVU
          hle c))
  have hb : Function.Bijective (κ ∘ φV ∘ hψ₀.equiv) := by
    rw [show κ ∘ φV ∘ hψ₀.equiv =
      g'.cohomologyResLETransport M q hle ∘ cohomologyOnBaseChange H₀ _ q ⊤ ∘
        LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _ e from funext hcomm]
    exact (g'.bijective_cohomologyResLETransport M q hle).comp
      (hBC.comp (LinearEquiv.bijective _))
  rw [← φ.coe_appₗ V]
  exact (Function.Bijective.of_comp_iff φV hψ₀.equiv.bijective).mp
    (hb.of_comp_left κ.injective)

/-- Bijectivity of the affine cohomology comparisons implies that the canonical higher direct
image base change map is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app_of_affineOpens
    (hBC : ∀ {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
      (hVU : V ≤ g ⁻¹ᵁ U), bijectiveCohomologyOnBaseChangeOfAffineOpens H q M hU hV hVU) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) :=
  Scheme.Modules.Hom.isIso_of_isBasis _ g.isBasis_range_affineOpens_le_preimage fun V ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_higherDirectImageBaseChange_app_app H q M
      V.val.2.property V.val.1.property V.property (hBC _ _ _))

/-- **Flat base change for higher direct images.** Let `g' ≫ f = f' ≫ g` be a cartesian square of
schemes with `g : Y' ⟶ Y` flat and `f : X ⟶ Y` quasi-compact and quasi-separated. For every
quasi-coherent `𝒪_X`-module `M` and every `q`, the base change map
`g^* R^q f_* M ⟶ R^q f'_* g'^* M` is an isomorphism. -/
theorem _root_.CategoryTheory.IsPullback.isIso_higherDirectImageBaseChange_app [Flat g] :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  refine H.isIso_higherDirectImageBaseChange_app_of_affineOpens q M ?_
  intro U hU V hV hVU
  let : Algebra Γ(Y, U) Γ(Y', V) := (g.appLE U V hVU).hom.toAlgebra
  have : Module.Flat Γ(Y, U) Γ(Y', V) := HasRingHomProperty.appLE @Flat g ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  let : (f ⁻¹ᵁ U).toScheme.Over (Spec (.of Γ(Y, U))) :=
    ⟨f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ hU.isoSpec.hom⟩
  let : (f' ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(Y', V))) :=
    ⟨f'.resLE V (f' ⁻¹ᵁ V) le_rfl ≫ hV.isoSpec.hom⟩
  have hle := (f'.preimage_mono hVU).trans (preimage_preimage_eq_of_comp_eq H.w U).le
  have : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.1 (f.isCompact_preimage hU.isCompact)
  have : QuasiSeparatedSpace (f ⁻¹ᵁ U) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ U).isOpen).1
      (f.isQuasiSeparated_preimage hU.isQuasiSeparated)
  exact bijective_cohomologyOnBaseChange (H.isPullback_resLE_preimage hU hV hVU hle)
    ((pullback (f ⁻¹ᵁ U).ι).obj M) (U := ⊤) isCompact_univ isQuasiSeparated_univ q

end TauCeti.AlgebraicGeometry
