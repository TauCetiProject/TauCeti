/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.ZeroSection
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.GroupLaw
import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Moving a section of a Weierstrass model to the origin

Let `W` be an elliptic Weierstrass curve over a commutative ring `R`. Its projective model is a
group scheme over `Spec R`, so translation carries any section to the zero section. A scheme over
`Spec R` that is isomorphic to the model therefore has, for each of its sections, an isomorphism to
the model carrying that section to the zero section. This gives a one-chart pointed
Weierstrass atlas.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace WeierstrassCurve

/-- If a scheme `X` over `Spec R` is isomorphic over `Spec R` to the projective model of an
elliptic Weierstrass curve `W`, then for every section `s` of `X` there is such an isomorphism
carrying `s` to the zero section. -/
theorem exists_pointed_iso_projModel_of_iso {R : Type u} [CommRing R] (W : WeierstrassCurve R)
    [W.IsElliptic] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X)
    (hs : s ≫ π = 𝟙 _) (e : X ≅ W.projModel) (he : e.hom ≫ W.projModelOver = π) :
    ∃ e' : X ≅ W.projModel, e'.hom ≫ W.projModelOver = π ∧ s ≫ e'.hom = W.projModelZero := by
  let P : 𝟙_ (Over (Spec (.of R))) ⟶ Over.mk W.projModelOver :=
    Over.homMk (s ≫ e.hom) (by simpa [Category.assoc, he] using hs)
  let t := TauCeti.leftTranslation P⁻¹
  have ht : t.hom.left ≫ W.projModelOver = W.projModelOver := Over.w t.hom
  have hP : (P ≫ t.hom).left = W.projModelZero := by simp [t, Hom.one_def]
  refine ⟨e ≪≫ (Over.forget _).mapIso t, ?_, ?_⟩
  · simp only [Iso.trans_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc, ht, he]
  · simpa only [Iso.trans_hom, Functor.mapIso_hom, Over.forget_map, Over.comp_left, P,
      Over.homMk_left, Category.assoc] using hP

/-- An isomorphism over `Spec R` with an elliptic Weierstrass model gives a pointed atlas
for any section of the source. Translation sends the given section to infinity. -/
theorem nonempty_pointedWeierstrassAtlas_of_iso {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) [W.IsElliptic] {X : Scheme.{u}} {π : X ⟶ Spec (.of R)}
    {s : Spec (.of R) ⟶ X} (hs : s ≫ π = 𝟙 _) (e : X ≅ W.projModel)
    (he : e.hom ≫ W.projModelOver = π) :
    Nonempty (TauCeti.AlgebraicGeometry.PointedWeierstrassAtlas π s) := by
  obtain ⟨e', he', h0⟩ := W.exists_pointed_iso_projModel_of_iso π s hs e he
  exact ⟨{
    index := PUnit
    chart _ := .ofIsPullback (𝟙 _) W e'.inv (.of_horiz_isIso ⟨by simp [← he']⟩) (by simp [← h0])
    covers z := ⟨PUnit.unit, z, rfl⟩ }⟩

end WeierstrassCurve
