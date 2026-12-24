/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates

/-!
# Sections that separate the points of a scheme over a base

Let `L` be a line bundle on a scheme `X` over a scheme `S`, with sections `s i`. The sections
*separate the points of `X` over `S`*
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.SeparatesPointsOver`) if they have no common zero
and two points of `X` with values in any scheme `T`, with the same image in `S` and a common
vector of homogeneous coordinates, are equal. Over an affine base
`Spec R` this says that the projective map of the `s i` is a monomorphism; for `X` proper over
`S` it is then a closed immersion, so the `s i` give a projective embedding of `X` over `S`.
The condition is stable under base change and under isomorphisms of line bundles.

## Main definitions

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.SeparatesPointsOver`: the sections `s i` of `L`
  separate the points of `X` over `S`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.SeparatesPointsOver.of_isPullback`: the condition
  pulls back along a pull-back square, for any lift of the sections.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.SeparatesPointsOver.of_iso`: it is invariant under
  isomorphisms of line bundles.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.separatesPointsOver_iff_mono_projectiveMap`: over
  `Spec R` it holds exactly when the projective map of the sections is a monomorphism.

## References

* R. Hartshorne, *Algebraic Geometry*, II.7.1 and II.7.3, for morphisms to projective space and
  the criterion for a closed immersion.
* Adapted from `New.LineBundle.IsProjEmbedding` in `src/Lib/General/Geometry/ProjectiveSpace.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
  (Apache 2.0, Copyright 2026 Anthropic, PBC), which separates points chart by chart; here the
  separation is stated with homogeneous coordinates and properness is not part of the condition.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X X' S S' : Scheme.{u}} {L : InvertibleSheaf X} {I : Type*} {s : I → Γ(L.obj, ⊤)}
  {f : X ⟶ S}

variable (L s f) in
/-- **Sections that separate points over a base.** The sections `s i` of a line bundle `L` on `X`
*separate the points of `X` over* `f : X ⟶ S` if they have no common zero, and two `T`-points of
`X` with the same image in `S` and a common vector of homogeneous coordinates are equal. -/
structure SeparatesPointsOver : Prop where
  /-- The sections have no common zero. -/
  iSup_nonvanishingLocus_eq_top : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤
  /-- Two points over the same point of `S` with a common vector of homogeneous coordinates are
  equal. -/
  eq_of_isHomogeneousCoordinates ⦃T : Scheme.{u}⦄ ⦃x y : T ⟶ X⦄ ⦃v : I → Γ(T, ⊤)⦄ :
    x ≫ f = y ≫ f → x.IsHomogeneousCoordinates L.obj s v → y.IsHomogeneousCoordinates L.obj s v →
      x = y

namespace SeparatesPointsOver

/-- **Base change.** If the sections `s i` of `L` separate the points of `X` over `S`, then for a
pull-back square `X' ⟶ X`, `X' ⟶ S'` over `S' ⟶ S` and a lift `Φ` of `X' ⟶ X` from `L` to a line
bundle `L'` on `X'`, the sections `Φ (s i)` separate the points of `X'` over `S'`. -/
theorem of_isPullback (h : L.SeparatesPointsOver s f) {g' : X' ⟶ X} {f' : X' ⟶ S'} {g : S' ⟶ S}
    (sq : IsPullback g' f' f g) {L' : InvertibleSheaf X'} {Φ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)}
    (hΦ : g'.IsSectionLift L.obj L'.obj Φ) : L'.SeparatesPointsOver (Φ ∘ s) f' where
  iSup_nonvanishingLocus_eq_top := by
    simp only [Function.comp_apply, hΦ.nonvanishingLocus_apply]
    exact g'.iSup_preimage_eq_top h.iSup_nonvanishingLocus_eq_top
  eq_of_isHomogeneousCoordinates T x y v hxy hx hy := by
    refine sq.hom_ext (h.eq_of_isHomogeneousCoordinates ?_ (hx.of_isSectionLift hΦ)
      (hy.of_isSectionLift hΦ)) hxy
    simp only [Category.assoc, sq.w, reassoc_of% hxy]

/-- The images of separating sections under an isomorphism of line bundles separate points. -/
theorem of_iso (h : L.SeparatesPointsOver s f) {N : InvertibleSheaf X} (e : L.obj ≅ N.obj) :
    N.SeparatesPointsOver (fun i ↦ e.hom.app ⊤ (s i)) f where
  iSup_nonvanishingLocus_eq_top := by
    simpa only [Scheme.Modules.nonvanishingLocus_hom_app] using h.iSup_nonvanishingLocus_eq_top
  eq_of_isHomogeneousCoordinates T x y v hxy hx hy :=
    h.eq_of_isHomogeneousCoordinates hxy (x.isHomogeneousCoordinates_iso_hom_app_iff e |>.1 hx)
      (y.isHomogeneousCoordinates_iso_hom_app_iff e |>.1 hy)

end SeparatesPointsOver

section Mono

variable {R I : Type u} [CommRing R] {s : I → Γ(L.obj, ⊤)} {f : X ⟶ Spec (.of R)}

/-- **Separation of points over an affine base.** Over `Spec R`, sections without common zero
separate the points of `X` exactly when their projective map is a monomorphism. -/
theorem separatesPointsOver_iff_mono_projectiveMap
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    L.SeparatesPointsOver s f ↔
      Mono (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover) := by
  refine ⟨fun h ↦ ⟨fun {T} x y hxy ↦ ?_⟩, fun _ ↦ ⟨hcover, fun T x y v hxy hx hy ↦
    L.eq_of_isHomogeneousCoordinates_of_comp_eq hcover f hxy hx hy⟩⟩
  let c : R →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  have hf : x ≫ f = y ≫ f := by
    have h_coeff : L.projectiveMap s c hcover ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) = f :=
      L.projectiveMap_appTop_toSpecCoeff s hcover f
    calc x ≫ f = (x ≫ L.projectiveMap s c hcover) ≫
          Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) := by
          rw [Category.assoc, h_coeff]
      _ = (y ≫ L.projectiveMap s c hcover) ≫
          Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I R) := congrArg (· ≫ _) hxy
      _ = y ≫ f := by rw [Category.assoc, h_coeff]
  -- `T` is covered by the preimages of the loci where `s i` does not vanish, the same for `x`, `y`
  have hW (i : I) : x ⁻¹ᵁ L.obj.nonvanishingLocus (s i) =
      y ⁻¹ᵁ L.obj.nonvanishingLocus (s i) := by
    rw [← L.projectiveMap_preimage_basicOpen s c hcover i, ← Scheme.Hom.comp_preimage, hxy,
      Scheme.Hom.comp_preimage]
  refine (T.openCoverOfIsOpenCover _
    (.mk (x.iSup_preimage_eq_top hcover))).hom_ext _ _ fun (i : I) ↦ ?_
  let ι := (x ⁻¹ᵁ L.obj.nonvanishingLocus (s i)).ι
  have hx : ⊤ ≤ (ι ≫ x) ⁻¹ᵁ L.obj.nonvanishingLocus (s i) := by
    simp [ι]
  have hy : ⊤ ≤ (ι ≫ y) ⁻¹ᵁ L.obj.nonvanishingLocus (s i) := by
    rw [Scheme.Hom.comp_preimage, ← hW]
    simp [ι]
  have hratio := L.appLE_sectionRatio_eq_of_comp_projectiveMap_eq s c hcover
    (x := ι ≫ x) (y := ι ≫ y) (by simp only [Category.assoc, c, hxy]) hx hy
  refine h.eq_of_isHomogeneousCoordinates (by simp only [Category.assoc, hf])
    (isHomogeneousCoordinates_appLE_sectionRatio hx) ?_
  rw [funext hratio]
  exact isHomogeneousCoordinates_appLE_sectionRatio hy

end Mono

end TauCeti.AlgebraicGeometry.InvertibleSheaf
