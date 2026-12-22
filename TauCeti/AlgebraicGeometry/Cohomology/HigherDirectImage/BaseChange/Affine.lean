/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-!
# Higher direct image base change on affine opens

In a Cartesian square with quasi-compact and quasi-separated original morphism and
quasi-coherent coefficients, the comparison on sections over an affine open `V` of the new
base `Y'` agrees with the cohomology comparison on the inverse images of `V` and an affine open
`U` of the original base `Y`, where `V ≤ g ⁻¹ᵁ U` for `g : Y' ⟶ Y`. Bijectivity of these
cohomology comparisons on an affine cover of the new base implies that the sheaf comparison
is an isomorphism.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules TensorProduct

universe u

noncomputable section

namespace CategoryTheory.IsPullback

open Scheme.Modules Scheme.Hom TauCeti.AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- Bijectivity of the degree-`q` cohomology comparison after extending scalars from the
coordinate ring of `U` on the original base `Y` to that of `V` on the new base `Y'`. The
coefficients are restricted to the inverse image of `U` and pulled back to the inverse image
of `V`. -/
abbrev BijectiveCohomologyBaseChangeOfAffineOpens
    (H : IsPullback g' f' f g) (q : ℕ) (M : X.Modules)
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) : Prop :=
  let := (g.appLE U V hVU).hom.toAlgebra
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  let H₀ := H.isPullback_resLE_preimage hU hV hVU
  Function.Bijective (cohomologyBaseChange H₀.toCommSq
    ((pullback (f ⁻¹ᵁ U).ι).obj M) q)

variable (H : IsPullback g' f' f g) (q : ℕ) [QuasiCompact f] [QuasiSeparated f]
  (M : X.Modules) [M.IsQuasicoherent]

/-- After the affine sections and restriction identifications, higher direct image base change
on sections over `V` in the new base `Y'` agrees on all tensors with the canonical cohomology
base change map for the restrictions over `U` in the original base `Y` and over `V`. -/
theorem higherDirectImageSectionsLinearEquiv_comp_higherDirectImageBaseChange_appₗ
    {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ g ⁻¹ᵁ U) :
    letI : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
    letI : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
    let N := (f.higherDirectImage q).obj M
    let := (g.appLE U V hVU).hom.toAlgebra
    let := Module.compHom Γ((pullback g).obj N, V) (g.appLE U V hVU).hom
    let := IsScalarTower.of_compHom Γ(Y, U) Γ(Y', V) Γ((pullback g).obj N, V)
    let := f.preimageOverAffineOpen hU
    let := f'.preimageOverAffineOpen hV
    let hle := H.toCommSq.preimage_le_preimage_of_le hVU
    let H₀ := H.isPullback_resLE_preimage hU hV hVU
    f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV ∘
        ((higherDirectImageBaseChange H.w q).app M).appₗ V ∘
        (g.isBaseChange_pullbackSectionsLE_appLE N hU hV hVU).equiv =
      g'.cohomologyResLETransport M q hle ∘
        cohomologyOnBaseChange H₀.toCommSq _ q ⊤ ∘
        LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _
          (f.higherDirectImageSectionsLinearEquiv M q hU) := by
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  intro N _ _ _ _ _ hle H₀
  funext z
  simp only [Function.comp_apply]
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul a s =>
    obtain ⟨c, rfl⟩ := (f.higherDirectImageSectionsAddEquiv M q hU).surjective s
    rw [IsBaseChange.equiv_tmul, LinearMap.coe_toLinearMapOfCompHom,
      LinearMap.map_smul, LinearEquiv.map_smul,
      LinearEquiv.baseChange_tmul,
      cohomologyOnBaseChange_tmul (R := Γ(Y, U)) (R' := Γ(Y', V)) H₀.toCommSq,
      cohomologyResLETransport_smul,
      higherDirectImageSectionsLinearEquiv_higherDirectImageSectionsAddEquiv]
    let κ := f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV
    let φ := (higherDirectImageBaseChange H.w q).app M
    exact congrArg (a • ·) ((congrArg κ (φ.appₗ_apply V _)).trans
        (higherDirectImageSectionsLinearEquiv_higherDirectImageBaseChange_app_app H.w q M
          hU hV hVU hle c))

/-- The affine cohomology comparison is bijective exactly when the canonical higher direct
image comparison is bijective on sections over the affine open `V` of the new base `Y'`. -/
theorem
    bijective_higherDirectImageBaseChange_app_app_iff_bijectiveCohomologyBaseChangeOfAffineOpens
    {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    Function.Bijective (((higherDirectImageBaseChange H.w q).app M).app V) ↔
      H.BijectiveCohomologyBaseChangeOfAffineOpens q M hU hV hVU := by
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  have hle : f' ⁻¹ᵁ V ≤ g' ⁻¹ᵁ f ⁻¹ᵁ U :=
    H.toCommSq.preimage_le_preimage_of_le hVU
  let N := (f.higherDirectImage q).obj M
  let φ := (higherDirectImageBaseChange H.w q).app M
  -- `f'⁻¹ V ⟶ f⁻¹ U` is the base change of `f⁻¹ U` along `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`.
  let := (g.appLE U V hVU).hom.toAlgebra
  let := Module.compHom Γ((pullback g).obj N, V) (g.appLE U V hVU).hom
  let := IsScalarTower.of_compHom Γ(Y, U) Γ(Y', V) Γ((pullback g).obj N, V)
  let := f.preimageOverAffineOpen hU
  let := f'.preimageOverAffineOpen hV
  let H₀ := H.isPullback_resLE_preimage hU hV hVU
  let eSections := (g.isBaseChange_pullbackSectionsLE_appLE N hU hV hVU).equiv
  let φV : Γ((pullback g).obj N, V) →ₗ[Γ(Y', V)]
      Γ((f'.higherDirectImage q).obj ((pullback g').obj M), V) :=
    φ.appₗ V
  let κ := f'.higherDirectImageSectionsLinearEquiv ((pullback g').obj M) q hV
  let C := (pullback (f ⁻¹ᵁ U).ι).obj M
  unfold BijectiveCohomologyBaseChangeOfAffineOpens
  rw [← H₀.toCommSq.bijective_cohomologyOnBaseChange_top_iff C q, ← φ.coe_appₗ V]
  have hl : Function.Bijective (κ ∘ φV ∘ eSections) ↔ Function.Bijective φV :=
    (κ.bijective.of_comp_iff' _).trans (Function.Bijective.of_comp_iff _ eSections.bijective)
  rw [← hl, H.higherDirectImageSectionsLinearEquiv_comp_higherDirectImageBaseChange_appₗ
    q M hU hV hVU,
    (g'.bijective_cohomologyResLETransport M q hle).of_comp_iff']
  exact Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)

/-- To check higher direct image base change, choose an affine cover `V` of the new base `Y'`
and, for each member `V j`, an affine open `U (i j)` of the original base `Y` with
`V j ≤ g ⁻¹ᵁ U (i j)`. It suffices to check the associated comparison on each `V j`. -/
theorem isIso_higherDirectImageBaseChange_app_of_baseAffineCover
    {ι J : Type*} (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (V : J → Y'.Opens) (hV : ∀ j, IsAffineOpen (V j)) (hcov : ⨆ j, V j = ⊤)
    (i : J → ι) (hVU : ∀ j, V j ≤ g ⁻¹ᵁ U (i j))
    (hBC : ∀ j, H.BijectiveCohomologyBaseChangeOfAffineOpens q M (hU (i j)) (hV j) (hVU j)) :
    IsIso ((higherDirectImageBaseChange H.w q).app M) := by
  have : QuasiCompact f' := MorphismProperty.of_isPullback H inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback H inferInstance
  refine Scheme.Modules.Hom.isIso_of_bijective_app
    (M := (pullback g).obj ((f.higherDirectImage q).obj M))
    (N := (f'.higherDirectImage q).obj ((pullback g').obj M)) _ hV hcov fun j ↦ ?_
  have hiff :=
    H.bijective_higherDirectImageBaseChange_app_app_iff_bijectiveCohomologyBaseChangeOfAffineOpens
      q M (hU (i j)) (hV j) (hVU j)
  exact hiff.mpr (hBC j)

end CategoryTheory.IsPullback
