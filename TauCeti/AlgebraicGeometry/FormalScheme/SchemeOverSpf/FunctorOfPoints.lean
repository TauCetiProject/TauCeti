/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.SchemeOverSpf.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.RestrictedYoneda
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

* `TauCeti.FormalScheme.schemePoints`: the presheaf on schemes of a formal scheme.
* `TauCeti.FormalScheme.schemePointsToSpec`: the monomorphism from the presheaf of `Spf A` to the
  functor of points of `Spec A`.
* `TauCeti.FormalScheme.isSheaf_schemePoints_ofSpf`: the presheaf of `Spf A` is an fpqc sheaf.
* `TauCeti.FormalScheme.spfSheaf`: the fppf sheaf of `Spf A`.
* `TauCeti.FormalScheme.specQuotientToSpfSheaf`: the thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal
  of definition `J`, as a monomorphism of presheaves on schemes.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. I, 10.4.6.
* [Stacks Project, Section 87.2](https://stacks.math.columbia.edu/tag/0AHY)
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace TauCeti.FormalScheme

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  {J : Ideal A} {W : Scheme.{u}}

/-- The presheaf on schemes of a formal scheme `X`, whose value on a scheme `W` is the set of
morphisms of formal schemes `W ⟶ X`. -/
@[expose]
noncomputable def schemePoints (X : FormalScheme.{u}) : Scheme.{u}ᵒᵖ ⥤ Type u :=
  (Presheaf.restrictedYoneda ofScheme).obj X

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
  property := .of_le Scheme.fppfTopology_le_fpqcTopology (isSheaf_schemePoints_ofSpf A)

/-- The thickening `Spec (A ⧸ J) ⟶ Spf A` of an ideal of definition `J`, as a morphism of presheaves
on schemes. -/
noncomputable def specQuotientToSpfSheaf (hJ : IsAdic J) :
    yoneda.obj (Spec (.of (A ⧸ J))) ⟶ (spfSheaf A).obj :=
  yonedaEquiv.symm (specQuotientι hJ)

/-- On `W`-valued points, the thickening `Spec (A ⧸ J) ⟶ Spf A` is composition with
`specQuotientι`. -/
@[simp]
theorem specQuotientToSpfSheaf_app_apply (hJ : IsAdic J) (g : W ⟶ Spec (.of (A ⧸ J))) :
    (specQuotientToSpfSheaf hJ).app (op W) g = ofScheme.map g ≫ specQuotientι hJ :=
  (yonedaEquiv_symm_app_apply (F := (spfSheaf A).obj) (specQuotientι hJ) (op W) g).trans
    (schemePoints_map_apply g (specQuotientι hJ))

instance (hJ : IsAdic J) : Mono (specQuotientToSpfSheaf hJ) :=
  (NatTrans.mono_iff_mono_app _).2 fun W ↦ (mono_iff_injective _).2 fun g₁ g₂ h ↦ by
    rw [specQuotientToSpfSheaf_app_apply, specQuotientToSpfSheaf_app_apply] at h
    exact ofScheme.map_injective ((cancel_mono _).1 h)

end TauCeti.FormalScheme
