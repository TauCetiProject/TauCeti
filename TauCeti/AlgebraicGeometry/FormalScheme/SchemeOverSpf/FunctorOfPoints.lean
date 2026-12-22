/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The functor of points of a formal spectrum on schemes

A formal scheme `X` defines the presheaf `W ↦ Hom(W, X)` on schemes (`FormalScheme.schemePoints`).
For an adic ring `A` with ideal of definition `I`, the morphism of schemes `W ⟶ Spec A` underlying a
morphism `W ⟶ Spf A` determines it, and a morphism `W ⟶ Spec A` arises in this way exactly when its
image lies in the closed subset `V(I)` (`FormalScheme.mem_range_toSpec_iff`). So the presheaf of
`Spf A` is a subpresheaf of the functor of points of `Spec A`. Since the condition on the image is
checked on a covering, it is a sheaf for the fpqc topology
(`FormalScheme.isSheaf_schemePoints_ofSpf`). The resulting fppf sheaf `FormalScheme.spfSheaf A` is
how `Spf A` is regarded as a stack over schemes.

## Main declarations

* `TauCeti.FormalScheme.mem_range_toSpec_iff`: the morphisms `W ⟶ Spec A` underlying a morphism to
  `Spf A` are those with image in `V(I)`.
* `TauCeti.FormalScheme.schemePoints`: the presheaf on schemes of a formal scheme.
* `TauCeti.FormalScheme.schemePointsToSpec`: the monomorphism from the presheaf of `Spf A` to the
  functor of points of `Spec A`.
* `TauCeti.FormalScheme.isSheaf_schemePoints_ofSpf`: the presheaf of `Spf A` is an fpqc sheaf.
* `TauCeti.FormalScheme.spfSheaf`: the fppf sheaf of `Spf A`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.4.6.
* [Stacks Project, Section 87.2](https://stacks.math.columbia.edu/tag/0AHY)
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {I : Ideal A} {W : Scheme.{u}}

/-- A morphism of schemes `f : W ⟶ Spec A` underlies a morphism `W ⟶ Spf A` exactly when its image
lies in the zero locus of an ideal of definition `I` of `A`. -/
theorem mem_range_toSpec_iff (hI : IsAdic I) {f : W ⟶ Spec (.of A)} :
    f ∈ Set.range (toSpec (W := W) (A := A)) ↔ Set.range f ⊆ PrimeSpectrum.zeroLocus I := by
  let φ : A →+* (ofScheme.obj W).presheaf.obj (op ⊤) :=
    ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom
  -- `φ a` is invertible at `x` exactly when `f x` lies in the basic open set of `a`.
  have hφ (a : A) (x : W) : a ∈ (f x).asIdeal ↔ x ∉ W.basicOpen (φ a) := by
    have h : f ⁻¹ᵁ PrimeSpectrum.basicOpen a = W.basicOpen (φ a) := by
      rw [← basicOpen_eq_of_affine (R := .of A), Scheme.preimage_basicOpen_top]
      -- By definition, `φ a` is `f.appTop` applied to the global function of `a`.
      rfl
    -- By definition, the points of the basic open set of `a` are the primes not containing `a`.
    rw [← h]
    exact not_not.symm
  have hcont : ContinuousOnAffines (ofScheme.obj W) A φ ↔
      Set.range f ⊆ PrimeSpectrum.zeroLocus I :=
    (continuousOnAffines_iff_residue hI φ).trans
      ⟨fun h _ ⟨x, hx⟩ a ha ↦ hx ▸ (hφ a x).2
          ((LocallyRingedSpace.Γevaluation_eq_zero_iff_notMem_basicOpen _ x _).1 (h a ha x)),
        fun h a ha x ↦ (LocallyRingedSpace.Γevaluation_eq_zero_iff_notMem_basicOpen _ x _).2
          ((hφ a x).1 (h ⟨x, rfl⟩ ha))⟩
  refine ⟨?_, fun h ↦ ⟨homOfContinuousOnAffines φ (hcont.2 h), ?_⟩⟩
  · rintro ⟨g, rfl⟩
    refine hcont.1 ?_
    have : φ = sectionsHom g := congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_toSpec_appTop g)
    exact this ▸ continuousOnAffines_sectionsHom g
  · exact ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of A)).inv).1
      ((ΓSpecIso_inv_toSpec_appTop _).trans
        (congrArg CommRingCat.ofHom (sectionsHom_homOfContinuousOnAffines φ (hcont.2 h)))))

/-- The presheaf on schemes of a formal scheme `X`, whose value on a scheme `W` is the set of
morphisms of formal schemes `W ⟶ X`. -/
@[expose]
noncomputable def schemePoints (X : FormalScheme.{u}) : Scheme.{u}ᵒᵖ ⥤ Type u :=
  ofScheme.op ⋙ yoneda.obj X

@[simp]
theorem schemePoints_obj (X : FormalScheme.{u}) (W : Scheme.{u}ᵒᵖ) :
    X.schemePoints.obj W = (ofScheme.obj W.unop ⟶ X) := (rfl)

/-- Restriction of a morphism `W ⟶ X` along a morphism of schemes is composition. -/
@[simp]
theorem schemePoints_map_apply {X : FormalScheme.{u}} {W' : Scheme.{u}} (g : W' ⟶ W)
    (f : ofScheme.obj W ⟶ X) : X.schemePoints.map g.op f = ofScheme.map g ≫ f := (rfl)

variable (A) in
/-- The morphism from the presheaf of `Spf A` to the functor of points of `Spec A`, sending a
morphism `W ⟶ Spf A` to its underlying morphism of schemes `W ⟶ Spec A`. -/
noncomputable def schemePointsToSpec :
    (ofSpf A).schemePoints ⟶ yoneda.obj (Spec (.of A)) where
  app W := ↾fun f ↦ toSpec (W := W.unop) f
  naturality _ _ g := by
    ext f
    exact toSpec_ofScheme_map_comp g.unop f

@[simp]
theorem schemePointsToSpec_app_apply (f : ofScheme.obj W ⟶ ofSpf A) :
    (schemePointsToSpec A).app (op W) f = toSpec f := (rfl)

instance : Mono (schemePointsToSpec A) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ ↦ (mono_iff_injective _).2 toSpec_injective

variable (A) in
/-- **The presheaf of `Spf A` on schemes is a sheaf** for the fpqc topology. -/
theorem isSheaf_schemePoints_ofSpf :
    Presheaf.IsSheaf Scheme.fpqcTopology (ofSpf A).schemePoints := by
  obtain ⟨-, hI, -⟩ := IsAdicRing.ideal_spec A
  refine (Presheaf.isSheaf_of_iso_iff (asIso (Subfunctor.toRange (schemePointsToSpec A)))).2
    ((isSheaf_iff_isSheaf_of_type _ _).2 ((Subfunctor.isSheaf_iff _
      ((isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.fpqcTopology.yoneda.obj _).property)).2
        fun W f hf ↦ (mem_range_toSpec_iff hI).2 ?_))
  -- The image of `f` is covered by the images of its restrictions to the members of a covering.
  rintro _ ⟨x, rfl⟩
  obtain ⟨Y, g, ⟨h, hg⟩, y, rfl⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology hf x
  exact (mem_range_toSpec_iff hI).1 ⟨h, hg⟩ ⟨y, rfl⟩

variable (A) in
/-- The fppf sheaf on schemes of the formal spectrum `Spf A` of an adic ring. -/
@[expose, simps]
noncomputable def spfSheaf : Sheaf Scheme.fppfTopology.{u} (Type u) where
  obj := (ofSpf A).schemePoints
  property := (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
    Scheme.fppfTopology_le_fpqcTopology
      ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_schemePoints_ofSpf A)))

end TauCeti.FormalScheme
