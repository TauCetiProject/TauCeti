/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Reduced
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Morphisms out of an étale scheme over a field are determined by geometric points

Let `X` be an étale scheme over a field `K` and `Ω` a separably closed field containing `K`.
Every point of `X` is the image of a point of `X` with values in `Ω`
(Mathlib's `AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed`), and `X` is reduced.
So two morphisms from `X` to a separated `K`-scheme that agree on all `Ω`-valued points agree:
their equalizer is a closed subscheme of the reduced scheme `X` containing every point.

This is what makes finite étale group schemes over a field, such as the torsion of an abelian
variety prime to the characteristic, detectable on points over a separable closure. Without
étaleness it fails: the Frobenius kernel `α_p` in characteristic `p` has a single geometric point,
yet its inclusion into the additive group is not the zero homomorphism.

## Main results

* `TauCeti.AlgebraicGeometry.hom_ext_of_etale_of_isSepClosed`: morphisms from an étale `K`-scheme
  to a separated `K`-scheme agreeing on all `Ω`-valued points are equal.
* `AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_etale_comp`: over a separably closed field,
  the points in the image of a scheme that is étale over the field have residue degree one.

## References

* The Stacks Project, Tag 03QR (schemes étale over a point).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- **Morphisms out of an étale scheme over a field are determined by geometric points.** Two
morphisms from an étale `K`-scheme `X` to a separated `K`-scheme `Y` are equal if they agree on
all points of `X` with values in a separably closed field `Ω` containing `K`. -/
theorem hom_ext_of_etale_of_isSepClosed {K Ω : Type u} [Field K] [Field Ω] [IsSepClosed Ω]
    [Algebra K Ω] {X Y : Over (Spec (.of K))} [Etale X.hom] [IsSeparated Y.hom] {f g : X ⟶ Y}
    (h : ∀ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ X, x ≫ f = x ≫ g) :
    f = g := by
  have : IsReduced X.left := X.hom.isReduced_of_smooth
  -- Every point of the étale scheme `X` lifts to an `Ω`-valued point.
  have hcover : ⋃ x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ X,
      Set.range x.left = Set.univ := Set.iUnion_eq_univ_iff.mpr fun x ↦ by
    obtain ⟨l, hl, rfl⟩ := Scheme.exists_fac_of_etale_of_isSepClosed X.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) x (Subsingleton.elim _ _)
    exact ⟨Over.homMk l hl, (default : Spec (.of Ω)), rfl⟩
  ext1
  exact ext_of_dense_iUnion_range_of_isSeparated Y.hom (by rw [Over.w f, Over.w g])
    (fun x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ X ↦ x.left)
    (hcover ▸ dense_univ) fun x ↦ congrArg CommaMorphism.left (h x)

end TauCeti.AlgebraicGeometry

/-- Let `X` be a scheme over a separably closed field and `g : Y ⟶ X` a morphism such that `Y` is
étale over the field. Every point of `X` in the image of `g` has residue degree one. -/
@[simp]
theorem AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_etale_comp.{u}
    {K : Type u} [Field K] [IsSepClosed K] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) (g : Y ⟶ X)
    [Etale (g ≫ f)] (y : Y) : f.residueDegree (g y) = 1 := by
  -- The point `y` is the image of a section of `Y`.
  obtain ⟨s, hs, rfl⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (g ≫ f) (𝟙 _) y
    (Subsingleton.elim _ _)
  rw [← Scheme.Hom.comp_apply]
  exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section
    ((Category.assoc _ _ _).trans hs) _
