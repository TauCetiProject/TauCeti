/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing

import TauCeti.AlgebraicGeometry.Cover.Open
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Closed subschemes of the relative Grassmannian cut out by ideals of points

Let `E` be a quasi-coherent `𝒪_X`-module on a scheme `X`. Over each affine open `U` of `X`, the
relative Grassmannian `G(k, E) = AlgebraicGeometry.Scheme.Modules.grassmannian E k` is the
Grassmannian scheme `G(k, Γ(E, U))` over `Spec Γ(X, U)`, whose points over a `Γ(X, U)`-algebra `A`
are the points of `G(k, A ⊗[Γ(X, U)] Γ(E, U); A)`. A closed condition on these points is an ideal
`I U N` of `A` for each such point `N`, compatible with base change in `A`; it cuts out a closed
subscheme `Module.Grassmannian.schemeIdealLocus` of `G(k, Γ(E, U))`. Examples are being a
two-sided Hopf ideal (`Module.Grassmannian.hopfIdealLocus`), when the sections of `E` are Hopf
algebras, and being stable under an endomorphism (`Module.Grassmannian.stableLocus`).

This file glues such closed conditions over the affine opens of `X`. Suppose that for affine opens
`V ≤ U` the condition over `V` on a point over a `Γ(X, V)`-algebra is the condition over `U` on its
image under `Γ(X, V) ⊗[Γ(X, U)] Γ(E, U) ≃ Γ(E, V)`. Then the closed subschemes over the affine
opens are compatible with the comparison morphisms `grassmannianChartMap`
(`AlgebraicGeometry.Scheme.Modules.comap_grassmannianChartMap_schemeIdealLocus`), so they glue
along the open cover of `G(k, E)` by the `G(k, Γ(E, U))`
(`AlgebraicGeometry.Scheme.IdealSheafData.glueOfLocallyDirected`) to a closed subscheme of the
relative Grassmannian over the arbitrary base `X`
(`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus`).
Its part over each affine open `U` is the closed subscheme of `G(k, Γ(E, U))` cut out by the
condition over `U`, as a scheme over `Spec Γ(X, U)`
(`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianIdealLocus_fromSpec`).

If `E` is finitely presented and every point ideal is finitely generated, the locus is locally
of finite presentation over `X`
(`AlgebraicGeometry.Scheme.Modules.locallyOfFinitePresentation_subschemeι_grassmannianIdealLocus_toBase`).

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus E I hI hres`: the closed subscheme of
  the relative Grassmannian glued from the closed subschemes of the `G(k, Γ(E, U))` cut out by
  the ideals `I U`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.comap_grassmannianι_grassmannianIdealLocus`: its inverse image
  on `G(k, Γ(E, U))` is the closed subscheme cut out by `I U`;
  `AlgebraicGeometry.Scheme.Modules.eq_grassmannianIdealLocus_iff` characterises it by these
  inverse images.
* `AlgebraicGeometry.Scheme.Modules.grassmannian_idealSheafData_ext` and
  `AlgebraicGeometry.Scheme.Hom.grassmannian_idealSheafData_ext_of_affinePairs`: ideal sheaves on
  the relative Grassmannian are determined by their inverse images on the parts over a family of
  affine opens covering the base, for instance those mapping into affine opens along a morphism.
* `AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianIdealLocus_fromSpec`: its part over an
  affine open `U` is the closed subscheme of `G(k, Γ(E, U))` cut out by `I U`, over `Spec Γ(X, U)`.
* `AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus_le_ker_toSchemeHom_comp_iff`: **the
  universal property on points**; the morphism from `Spec A` classifying a point `N` over an
  affine open `U` factors through the closed subscheme exactly when `I U N = ⊥`.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  closed conditions on the Grassmannian.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

/-- **Ideal sheaves on a relative Grassmannian are determined on a cover of the base.** For a
family of affine opens `V i` covering `X`, two ideal sheaves on `G(k, E)` agree as soon as their
inverse images on the parts `G(k, Γ(E, V i))` over the `V i` agree. -/
theorem grassmannian_idealSheafData_ext {X : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent]
    {k : ℕ} {ι : Type*} {V : ι → X.affineOpens} (hV : ⨆ i, (V i).val = ⊤)
    {J₁ J₂ : (grassmannian E k).IdealSheafData}
    (h : ∀ i, J₁.comap (grassmannianι E k (V i)) = J₂.comap (grassmannianι E k (V i))) :
    J₁ = J₂ := by
  refine ext_of_comap_iSup_opensRange_eq_top (fun i ↦ grassmannianι E k (V i)) ?_ h
  simp only [opensRange_grassmannianι, ← Scheme.Hom.preimage_iSup, hV, Scheme.Hom.preimage_top]

section

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] {k : ℕ}
  (I : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A],
    G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A) → Ideal A)
  (hI : ∀ (U : X.affineOpens) {A B : Type u} [CommRing A] [Algebra Γ(X, U.val) A] [CommRing B]
    [Algebra Γ(X, U.val) B] (f : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), I U (map f N) = Ideal.map f (I U N))
  (hres : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      I U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = I V N)

include hres in
/-- **The closed subschemes over the affine opens are compatible.** For affine opens `V ≤ U`, the
inverse image along `grassmannianChartMap : G(k, Γ(E, V)) ⟶ G(k, Γ(E, U))` of the closed
subscheme cut out by `I U` is the closed subscheme cut out by `I V`. -/
theorem comap_grassmannianChartMap_schemeIdealLocus {U V : X.affineOpens} (h : V.val ≤ U.val) :
    (schemeIdealLocus (I U) (hI U)).comap (grassmannianChartMap E k h) =
      schemeIdealLocus (I V) (hI V) := by
  let _ := restrictionAlgebra h
  let _ := restrictionModule E h
  have _ := isScalarTower_restriction E h
  rw [grassmannianChartMap_eq]
  exact IsBaseChange.comap_grassmannianSchemeHom_schemeIdealLocus _ (I U) (hI U) (I V) (hI V)
    (hres h)

/-- The **closed subscheme of the relative Grassmannian cut out by ideals of points**: for closed
conditions `I U` on the points of the Grassmannians `G(k, Γ(E, U))` over the affine opens `U` of
`X`, compatible with restriction to smaller affine opens, the closed subscheme of `G(k, E)` whose
part over each affine open `U` is the closed subscheme of `G(k, Γ(E, U))` cut out by `I U`
(`AlgebraicGeometry.Scheme.Modules.comap_grassmannianι_grassmannianIdealLocus`). -/
noncomputable def grassmannianIdealLocus : (grassmannian E k).IdealSheafData :=
  glueOfLocallyDirected (grassmannianOpenCover E k) (fun U ↦ schemeIdealLocus (I U) (hI U))
    fun h ↦ comap_grassmannianChartMap_schemeIdealLocus E I hI hres (leOfHom h)

/-- The inverse image of `grassmannianIdealLocus` on the part `G(k, Γ(E, U))` of the relative
Grassmannian over an affine open `U` is the closed subscheme cut out by `I U`. -/
@[simp]
theorem comap_grassmannianι_grassmannianIdealLocus (U : X.affineOpens) :
    (grassmannianIdealLocus E I hI hres).comap (grassmannianι E k U) =
      schemeIdealLocus (I U) (hI U) :=
  comap_glueOfLocallyDirected (grassmannianOpenCover E k) _
    (fun h ↦ comap_grassmannianChartMap_schemeIdealLocus E I hI hres (leOfHom h)) U

/-- **Uniqueness of the glued closed subscheme.** An ideal sheaf on the relative Grassmannian is
`grassmannianIdealLocus` exactly when its inverse image on each part `G(k, Γ(E, U))` over an affine
open `U` is the closed subscheme cut out by `I U`. -/
theorem eq_grassmannianIdealLocus_iff {J : (grassmannian E k).IdealSheafData} :
    J = grassmannianIdealLocus E I hI hres ↔
      ∀ U : X.affineOpens, J.comap (grassmannianι E k U) = schemeIdealLocus (I U) (hI U) :=
  eq_glueOfLocallyDirected_iff (grassmannianOpenCover E k) _
    fun h ↦ comap_grassmannianChartMap_schemeIdealLocus E I hI hres (leOfHom h)

/-- **The closed subscheme over an affine open.** For an affine open `U` of `X`, the part of
`grassmannianIdealLocus` over `U` is the closed subscheme of `G(k, Γ(E, U))` cut out by `I U`: the
square formed by `Spec Γ(X, U) ⟶ X` and the structure morphisms of the two closed subschemes is a
pullback square. -/
theorem isPullback_grassmannianIdealLocus_fromSpec (U : X.affineOpens) :
    IsPullback
      (subschemeMap (schemeIdealLocus (I U) (hI U)) (grassmannianIdealLocus E I hI hres)
        (grassmannianι E k U)
        (le_map_iff_comap_le.2 (comap_grassmannianι_grassmannianIdealLocus E I hI hres U).le))
      ((schemeIdealLocus (I U) (hI U)).subschemeι ≫ toSpec Γ(X, U.val) Γ(E, U.val) k)
      ((grassmannianIdealLocus E I hI hres).subschemeι ≫ grassmannianToBase E k)
      U.property.fromSpec :=
  -- the closed subscheme cut out by `I U` is the inverse image of the glued one, and inverse
  -- images of closed subschemes along a base change are base changes
  isPullback_subschemeMap_of_eq (comap_grassmannianι_grassmannianIdealLocus E I hI hres U).symm
    (isPullback_grassmannianι_fromSpec E k U).flip

/-- **The universal property of `grassmannianIdealLocus` on points.** For an affine open `U` of
`X`, a `Γ(X, U)`-algebra `A` and a point `N` of `G(k, A ⊗[Γ(X, U)] Γ(E, U); A)`, the morphism
`Spec A ⟶ G(k, E)` classifying `N` through the part over `U` factors through the closed
subscheme exactly when `I U N` vanishes. -/
theorem grassmannianIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens) {A : Type u}
    [CommRing A] [Algebra Γ(X, U.val) A] (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) :
    grassmannianIdealLocus E I hI hres ≤ (toSchemeHom N ≫ grassmannianι E k U).ker ↔
      I U N = ⊥ := by
  rw [← map_ker, le_map_iff_comap_le, comap_grassmannianι_grassmannianIdealLocus,
    schemeIdealLocus_le_ker_toSchemeHom_iff]

end

variable {X : Scheme.{u}} (E : X.Modules) [E.IsFinitePresentation] {k : ℕ}
  (I : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A],
    G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A) → Ideal A)
  (hI : ∀ (U : X.affineOpens) {A B : Type u} [CommRing A] [Algebra Γ(X, U.val) A] [CommRing B]
    [Algebra Γ(X, U.val) B] (f : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), I U (map f N) = Ideal.map f (I U N))
  (hres : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      I U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = I V N)

/-- Finitely generated point ideals in the relative Grassmannian of a finitely presented
sheaf cut out a scheme locally of finite presentation over the base. -/
theorem locallyOfFinitePresentation_subschemeι_grassmannianIdealLocus_toBase
    (hfg : ∀ (U : X.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A]
      (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)), (I U N).FG) :
    LocallyOfFinitePresentation
      ((grassmannianIdealLocus E I hI hres).subschemeι ≫ grassmannianToBase E k) := by
  -- Both inferInstance and inferInstanceAs fail for this property at the pinned Lean version;
  -- apply Mathlib's registered locality instance explicitly instead.
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
  refine X.directedAffineCover.of_forall_isPullback @LocallyOfFinitePresentation
    fun (U : X.affineOpens) ↦ ?_
  have := E.finitePresentation_sections_of_isAffineOpen U.val U.property
  let p := (schemeIdealLocus (I U) (hI U)).subschemeι ≫ toSpec Γ(X, U.val) Γ(E, U.val) k
  have := locallyOfFinitePresentation_schemeIdealLocus_subschemeι (I U) (hI U) (hfg U)
  have : LocallyOfFinitePresentation p := inferInstance
  have h := isPullback_grassmannianIdealLocus_fromSpec E I hI hres U
  let a := subschemeMap (schemeIdealLocus (I U) (hI U)) (grassmannianIdealLocus E I hI hres)
    (grassmannianι E k U)
    (le_map_iff_comap_le.2 (comap_grassmannianι_grassmannianIdealLocus E I hI hres U).le)
  refine ⟨_, a, p ≫ U.property.isoSpec.inv, ?_,
    locallyOfFinitePresentation_comp p U.property.isoSpec.inv⟩
  refine h.of_iso (Iso.refl _) (Iso.refl _) U.property.isoSpec.symm (Iso.refl _)
    (by simp [a]) (by simp [p]) (by simp) ?_
  exact U.property.isoSpec_inv_ι.symm

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

/-- For a morphism `f : Y ⟶ X`, two ideal sheaves on the relative Grassmannian `G(k, F)` of a
quasi-coherent sheaf on `Y` agree as soon as their inverse images on the parts over the affine
opens `V` of `Y` mapping into an affine open of `X` agree. -/
theorem grassmannian_idealSheafData_ext_of_affinePairs {X Y : Scheme.{u}} (f : Y ⟶ X)
    {F : Y.Modules} [F.IsQuasicoherent] {k : ℕ} {J₁ J₂ : (Modules.grassmannian F k).IdealSheafData}
    (h : ∀ (V : Y.affineOpens) (U : X.affineOpens), V.val ≤ f ⁻¹ᵁ U.val →
      J₁.comap (Modules.grassmannianι F k V) = J₂.comap (Modules.grassmannianι F k V)) :
    J₁ = J₂ :=
  Modules.grassmannian_idealSheafData_ext (V := fun V : {V : Y.affineOpens //
      ∃ U : X.affineOpens, V.val ≤ f ⁻¹ᵁ U.val} ↦ V.val) f.iSup_affineOpens_le_preimage_eq_top
    fun V ↦ V.property.elim fun U hVU ↦ h V.val U hVU

end AlgebraicGeometry.Scheme.Hom
