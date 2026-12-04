/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.CategoryTheory.Thin

/-!
# Changes of homogeneous coordinates for projective maps

Postcomposition with a graded substitution of homogeneous coordinates is given by evaluating
the substituted linear forms in the generating sections of the line bundle. This compares
the maps obtained from different frames of a linear system.

Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
`QPainleve/AlgebraicGeometry/ProjectiveSpectrum/Sections/CoordinateChange.lean`.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {R I : Type u} [CommRing R]
  (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
  (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "𝒯" => Proj.twistingSheaf 𝒜 1
local notation "g" => L.projectiveMap s c hcover
local notation "e" => L.projectiveMapPullbackTwistingSheafIso s c hcover

/-- Evaluate a homogeneous linear form on the sections defining the projective map. -/
noncomputable def evalProjectiveLinearForm : 𝒜 1 →+ Γ(L.obj, ⊤) :=
  ((e).hom.app ⊤).hom.comp
    (((g).pullbackSectionsLE 𝒯 ⊤ ⊤ (g).preimage_top.ge).toAddMonoidHom.comp
      (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤))

/-- The value of a homogeneous linear form is the pullback of its section of `𝒪(1)`
under the twisting-sheaf isomorphism. -/
theorem evalProjectiveLinearForm_apply (p : 𝒜 1) :
    L.evalProjectiveLinearForm s c hcover p =
      (e).hom.app ⊤ ((g).pullbackSectionsLE 𝒯 ⊤ ⊤ (g).preimage_top.ge
        (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤ p)) :=
  (rfl)

/-- Evaluating a variable gives the section assigned to its coordinate. -/
@[simp]
theorem evalProjectiveLinearForm_X (i : I) :
    L.evalProjectiveLinearForm s c hcover
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ = s i := by
  rw [evalProjectiveLinearForm_apply, ← Proj.polynomialCoordinateSection_def]
  simpa only [CategoryTheory.Functor.map_apply_eq_self] using
    L.projectiveMapPullbackTwistingSheafIso_hom_coordinate s c hcover ⊤
      (V := ⊤) (g).preimage_top.ge i

/-- Evaluating a scalar multiple of a linear form pulls the scalar back by the
coefficient homomorphism. -/
@[simp]
theorem evalProjectiveLinearForm_smul (r : R) (p : 𝒜 1) :
    L.evalProjectiveLinearForm s c hcover (r • p) =
      c r • L.evalProjectiveLinearForm s c hcover p := by
  rw [evalProjectiveLinearForm_apply, evalProjectiveLinearForm_apply,
    ← Proj.toSpecCoeff_appTop_smul_toTwistingSheaf, map_smulₛₗ, Hom.app_smul]
  have htop : (g).appLE ⊤ ⊤ (g).preimage_top.ge = (g).appTop := (g).appLE_eq_app
  have hc : (g).appLE ⊤ ⊤ (g).preimage_top.ge
      ((Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = c r := by
    rw [htop, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      L.projectiveMap_toSpecCoeff s c hcover, Scheme.Hom.comp_appTop,
      Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality, ConcreteCategory.comp_apply,
      Iso.inv_hom_id_apply]
    rfl
  rw [hc]

variable {S J : Type u} [CommRing S]

local notation "ℬ" => MvPolynomial.homogeneousSubmodule J S
local notation "𝒰" => Proj.twistingSheaf ℬ 1

/-- Postcomposing the morphism from a generating family of sections with a graded projective
map evaluates the substituted linear forms in the same sections. These evaluations again
generate the line bundle. -/
theorem projectiveMap_comp_gradedMap (F : ℬ →+*ᵍ 𝒜)
    (hF : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map F)
    (d : S →+* Γ(X, ⊤))
    (hd : g ≫ Proj.map F hF ≫ Proj.toSpecCoeff ℬ = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom d)) :
    let t (j : J) := L.evalProjectiveLinearForm s c hcover
      ⟨F (MvPolynomial.X j), F.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j)⟩
    ∃ ht : ⨆ j, L.obj.nonvanishingLocus (t j) = ⊤,
      g ≫ Proj.map F hF = L.projectiveMap t d ht := by
  intro t
  let p := Proj.map F hF
  let E := Proj.pullbackTwistingSheafIso F hF MvPolynomial.X
    MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top S J) 1
  let φ : (Scheme.Modules.pullback (g ≫ p)).obj 𝒰 ≅ L.obj :=
    ((Scheme.Modules.pullbackComp g p).app 𝒰).symm ≪≫ (Scheme.Modules.pullback g).mapIso E ≪≫ e
  have hmap (j : J) :
      E.hom.app ⊤ (p.pullbackSectionsLE 𝒰 ⊤ ⊤ p.preimage_top.ge
        (Proj.polynomialCoordinateSection ⊤ j)) =
      Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤
        ⟨F (MvPolynomial.X j), F.map_mem (MvPolynomial.X_mem_homogeneousSubmodule j)⟩ := by
    let x : ℬ 1 := ⟨MvPolynomial.X j, MvPolynomial.X_mem_homogeneousSubmodule j⟩
    have h := Proj.pullbackTwistingSheafMap_app_pullbackSections F hF 1 ⊤
      (Proj.toTwistingSheaf ℬ (rfl : (1 : ℤ) = 1) ⊤ x)
    have hform := Proj.comap_toTwistingSheaf F hF (U := ⊤) (V := ⊤)
      Set.Subset.rfl (rfl : (1 : ℤ) = 1) x
    dsimp only [E, p]
    rw [Proj.pullbackTwistingSheafIso_hom, Scheme.Hom.pullbackSectionsLE_top,
      Proj.polynomialCoordinateSection_def]
    exact h.trans hform
  have hcoord (j : J) :
      φ.hom.app ⊤ ((g ≫ p).pullbackSectionsLE 𝒰 ⊤ ⊤ (g ≫ p).preimage_top.ge
        (Proj.polynomialCoordinateSection ⊤ j)) = t j := by
    simp only [φ, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
      Hom.comp_app, ConcreteCategory.comp_apply, evalProjectiveLinearForm_apply, t]
    rw [Scheme.Hom.pullbackSectionsLE_comp p 𝒰 ⊤ g ⊤ p.preimage_top.ge (g).preimage_top.ge,
      Scheme.Hom.pullbackSectionsLE_naturality, hmap]
  have ht : ⨆ j, L.obj.nonvanishingLocus (t j) = ⊤ := by
    simpa only [L.preimage_basicOpen_eq_nonvanishingLocus_of_pullback t (g ≫ p) φ hcoord] using
      (g ≫ p).iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top S J)
  exact ⟨ht, L.eq_projectiveMap_of_pullback t d ht (g ≫ p)
    (by simpa only [p, Category.assoc] using hd) φ hcoord⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
