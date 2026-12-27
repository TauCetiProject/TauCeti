/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.EffectiveLocus
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Trivialization
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral

/-!
# Translates of the locus of effective classes to degree zero

Let `f : X ⟶ Spec k` be a smooth proper geometrically connected curve over a field `k`, and let `J`
be a scheme representing the degree-zero Picard sheaf, such as the Jacobian. A section `x` of
`Picᵈ_{X/k}` identifies `Picᵈ_{X/k}` with `J`, by `a ↦ a - x` (`picardComponentIsoOfSection`). This
file describes the translate `W_d - x ⊆ J` of the locus `W_d` of effective classes, as an ideal
sheaf on `J` (`effectivePicardLocusTranslate`).

The section `x` is arbitrary. It can be the class of `d` times a rational point of the curve, or of
`d` times a divisor of degree one, but it need not be the class of a divisor on `X`. If `X` has
genus `g > 0`, then the theta divisor of a pointed curve is a translate of `W_{g-1}`; see
`TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor`.

A morphism `a` to `J` factors through `W_d - x` exactly when `a + x` factors through `W_d`. So a
field-valued point `a` lies on `W_d - x` exactly when `a + x` is the class of a line bundle with a
nonzero global section.

## Main declarations

* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate`: the ideal sheaf of `W_d - x`;
* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate_eq_comap`: it is the inverse image of
  the ideal sheaf of `W_d` under `a ↦ a + x`;
* `TauCeti.AlgebraicGeometry.exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff`,
  `TauCeti.AlgebraicGeometry.exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff_exists`:
  the field-valued points of `W_d - x`, in terms of line bundles with a nonzero global section;
* `TauCeti.AlgebraicGeometry.geometricallyIntegral_effectivePicardLocusTranslate`: `W_d - x` is
  geometrically integral.

## References

* J. S. Milne, *Abelian varieties* (2008), Part III, *Jacobian varieties*, Section 6, for the
  translates of the subvarieties `W^r`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {d : ℕ} [HasPicardComponent f d] [HasPicardComponent f 0]
  (x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent f d) {J : Over (Spec (.of k))}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- The **translate `W_d - x`** of the locus `W_d` of effective classes by a section `x` of
`Picᵈ_{X/k}`, as an ideal sheaf on a scheme `J` representing the degree-zero Picard sheaf, such as
the Jacobian: the kernel of the closed immersion `W_d ⟶ J`, `a ↦ a - x`. -/
def effectivePicardLocusTranslate : J.left.IdealSheafData :=
  (effectivePicardLocusι f d ≫ (picardComponentIsoOfSection x hPic).hom).left.ker

/-- The translate `W_d - x` is the kernel of the closed immersion `W_d ⟶ J`, `a ↦ a - x`. -/
theorem effectivePicardLocusTranslate_def :
    effectivePicardLocusTranslate x hPic =
      (effectivePicardLocusι f d ≫ (picardComponentIsoOfSection x hPic).hom).left.ker :=
  (rfl)

/-- The translate `W_d - x` is the inverse image of `W_d` under the translation `a ↦ a + x` from
`J` to `Picᵈ_{X/k}`. -/
theorem effectivePicardLocusTranslate_eq_comap :
    effectivePicardLocusTranslate x hPic =
      (effectivePicardLocusι f d).left.ker.comap (picardComponentIsoOfSection x hPic).inv.left := by
  rw [effectivePicardLocusTranslate, Over.comp_left, Scheme.Hom.ker_comp]
  exact Scheme.IdealSheafData.map_hom_eq_comap_inv _
    ((Over.forget _).mapIso (picardComponentIsoOfSection x hPic))

/-- **The points of the translate `W_d - x`.** A morphism `a` to `J` factors through the closed
subscheme `W_d - x` exactly when its translate `a + x` factors through `W_d`. -/
theorem
    exists_comp_subschemeι_effectivePicardLocusTranslate_iff_exists_comp_effectivePicardLocusι
    {T : Over (Spec (.of k))} (a : T ⟶ J) :
    (∃ p : T.left ⟶ (effectivePicardLocusTranslate x hPic).subscheme,
        p ≫ (effectivePicardLocusTranslate x hPic).subschemeι = a.left) ↔
      ∃ q : T ⟶ effectivePicardLocus f d,
        q ≫ effectivePicardLocusι f d = a ≫ (picardComponentIsoOfSection x hPic).inv := by
  -- Both sides say that the ideal sheaf of the closed subscheme vanishes on `T`.
  have key : effectivePicardLocusTranslate x hPic ≤ a.left.ker ↔
      (effectivePicardLocusι f d).left.ker ≤
        (a ≫ (picardComponentIsoOfSection x hPic).inv).left.ker := by
    rw [effectivePicardLocusTranslate_eq_comap, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      ← Scheme.Hom.ker_comp, ← Over.comp_left]
  constructor
  · rintro ⟨p, hp⟩
    have h := p.le_ker_comp (effectivePicardLocusTranslate x hPic).subschemeι
    rw [hp, Scheme.IdealSheafData.ker_subschemeι] at h
    exact ⟨closedImmersionOverLift _ _ (key.mp h), closedImmersionOverLift_comp _ _ _⟩
  · rintro ⟨q, hq⟩
    have h := q.left.le_ker_comp (effectivePicardLocusι f d).left
    rw [← Over.comp_left, hq, ← key] at h
    exact ⟨IsClosedImmersion.lift (effectivePicardLocusTranslate x hPic).subschemeι a.left
      (by rwa [Scheme.IdealSheafData.ker_subschemeι]), IsClosedImmersion.lift_fac _ _ _⟩

section FieldPoint

variable {K : Type u} [Field K] {g : Spec (.of K) ⟶ Spec (.of k)}

variable {x hPic} in
/-- **The field-valued points of the translate `W_d - x`.** Let `K` be a field, `a` a `K`-point of
`J`, and `L` a line bundle on `X_K` whose class is `a + x`. Then `a` lies on `W_d - x` exactly when
`L` has a nonzero global section. If `K` is algebraically closed, such an `L` always exists, by
`exists_relativePicardToFppfSheaf_app_eq_of_isAlgClosed`. -/
-- The type of the first summand is given explicitly, as in
-- `picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val`.
theorem exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff
    {a : Over.mk g ⟶ J} {L : InvertibleSheaf (pullback g f)}
    (hL : (relativePicardToFppfSheaf f).app (op (Over.mk g))
        (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) =
      HAdd.hAdd (α := ((relativePicardFppfSheaf f).obj ⋙
          forget AddCommGrpCat).obj (op (Over.mk g)))
        ((relativePicardDegreeZeroFppfSheafι f).hom.app (op (Over.mk g)) (hPic.homEquiv a))
        ((picardComponentRepresentableBy f d).homEquiv (toUnit (Over.mk g) ≫ x)).val) :
    (∃ p : Spec (.of K) ⟶ (effectivePicardLocusTranslate x hPic).subscheme,
        p ≫ (effectivePicardLocusTranslate x hPic).subschemeι = a.left) ↔
      Nontrivial Γ(L.obj, ⊤) := by
  refine
    (exists_comp_subschemeι_effectivePicardLocusTranslate_iff_exists_comp_effectivePicardLocusι
      x hPic a).trans (exists_comp_effectivePicardLocusι_eq_iff ?_)
  rw [picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val, hL]

/-- A geometric point `a` of `J` lies on the translate `W_d - x` exactly when `a + x` is the class
of a line bundle with a nonzero global section. -/
theorem exists_comp_subschemeι_effectivePicardLocusTranslate_eq_iff_exists [IsAlgClosed K]
    (a : Over.mk g ⟶ J) :
    (∃ p : Spec (.of K) ⟶ (effectivePicardLocusTranslate x hPic).subscheme,
        p ≫ (effectivePicardLocusTranslate x hPic).subschemeι = a.left) ↔
      ∃ L : InvertibleSheaf (pullback g f), Nontrivial Γ(L.obj, ⊤) ∧
        (relativePicardToFppfSheaf f).app (op (Over.mk g))
            (relativePicardAddPresheafMk f (op (Over.mk g)) (LineBundleClass.mk L)) =
          HAdd.hAdd (α := ((relativePicardFppfSheaf f).obj ⋙
              forget AddCommGrpCat).obj (op (Over.mk g)))
            ((relativePicardDegreeZeroFppfSheafι f).hom.app (op (Over.mk g)) (hPic.homEquiv a))
            ((picardComponentRepresentableBy f d).homEquiv (toUnit (Over.mk g) ≫ x)).val := by
  refine
    (exists_comp_subschemeι_effectivePicardLocusTranslate_iff_exists_comp_effectivePicardLocusι
      x hPic a).trans ?_
  rw [exists_comp_effectivePicardLocusι_eq_iff_exists,
    picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val]

end FieldPoint

/-- The closed subscheme `W_d - x` is geometrically integral. In particular it is reduced and
irreducible, also after extension of the base field. -/
theorem geometricallyIntegral_effectivePicardLocusTranslate :
    GeometricallyIntegral ((effectivePicardLocusTranslate x hPic).subschemeι ≫ J.hom) := by
  rw [effectivePicardLocusTranslate_def]
  let i := effectivePicardLocusι f d ≫ (picardComponentIsoOfSection x hPic).hom
  have : QuasiCompact i.left := by
    rw [Over.comp_left]
    infer_instance
  have : GeometricallyIntegral (i.left ≫ J.hom) := by
    rw [Over.w]
    exact geometricallyIntegral_effectivePicardLocus f d
  exact i.left.geometricallyIntegral_imageι_comp J.hom

end

end TauCeti.AlgebraicGeometry
