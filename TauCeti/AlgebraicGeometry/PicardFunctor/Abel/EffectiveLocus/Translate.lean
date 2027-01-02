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
import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy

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
`TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor.Basic`. So is the theta divisor of a
class of degree one; see `TauCeti.AlgebraicGeometry.PicardFunctor.Abel.ThetaDivisor.OfClass`.

A morphism `a` to `J` factors through `W_d - x` exactly when `a + x` factors through `W_d`. So a
field-valued point `a` lies on `W_d - x` exactly when `a + x` is the class of a line bundle with a
nonzero global section.

As a closed subscheme, `W_d - x` is the scheme-theoretic image of the morphism `D ↦ 𝒪(D) - x` on
effective divisors of degree `d`. In degree zero it is the point `-x`. Replacing `x` by `c + x`
translates it by `-c`.

## Main declarations

* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate`: the ideal sheaf of `W_d - x`;
* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate_eq_comap`: it is the inverse image of
  the ideal sheaf of `W_d` under `a ↦ a + x`;
* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate_eq_ker_abelMorphismOfDegree_comp`: it is
  the ideal sheaf of the image of `D ↦ 𝒪(D) - x`;
* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate_of_degree_zero`: `W_0 - x` is the point
  `-x`;
* `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate_comp_inv_eq_comap_mulLeft`,
  `TauCeti.AlgebraicGeometry.effectivePicardLocusTranslate_comp_inv_eq_map_mulLeft`:
  `W_d - (c + x)` is the translate of `W_d - x` by `-c`;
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

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

attribute [local instance] isRepresentableHilbertFunctorCurve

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

/-- **The translate `W_d - x` is the image of `D ↦ 𝒪(D) - x`**: it is the ideal sheaf of the
scheme-theoretic image of this morphism, on any scheme representing the effective divisors of
degree `d`. -/
theorem effectivePicardLocusTranslate_eq_ker_abelMorphismOfDegree_comp {D : Over (Spec (.of k))}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D) :
    effectivePicardLocusTranslate x hPic =
      (abelMorphismOfDegree f rD (picardComponentRepresentableBy f d) ≫
        (picardComponentIsoOfSection x hPic).hom).left.ker := by
  rw [effectivePicardLocusTranslate_def,
    ← uniqueUpToIso_hom_comp_abelMorphismOfDegree f rD
      (relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f d),
    ← hilbertAbelMorphism_def]
  simp only [Over.comp_left, Category.assoc, Scheme.Hom.ker_comp_of_isIso]
  rw [Scheme.Hom.ker_comp, Scheme.Hom.ker_comp, ker_effectivePicardLocusι]

omit [HasPicardComponent f d] in
/-- **In degree zero the translate is a point**: `W_0 - x` is the ideal sheaf of the point `-x`. -/
theorem effectivePicardLocusTranslate_of_degree_zero
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent f (0 : ℕ)) (c : 𝟙_ (Over (Spec (.of k))) ⟶ J)
    (hc : (relativePicardDegreeZeroFppfSheafι f).hom.app _ (hPic.homEquiv c) =
      -((picardComponentRepresentableBy f (0 : ℕ)).homEquiv x).val) :
    effectivePicardLocusTranslate x hPic = c.left.ker := by
  let r := relativeEffectiveCartierDegreeSubfunctorRepresentableByHilbert f 0
  -- The scheme of divisors of degree zero is `Spec k`, and its point is sent to `-x`.
  have : IsIso (toUnit (hilbertFunctor f 0).reprX).left := by
    rw [Over.toUnit_left]
    exact isIso_hom_of_representableBy_relativeEffectiveCartierDegreeSubfunctor_zero r
  have h₀ : ((picardComponentRepresentableBy f (0 : ℕ)).homEquiv
      (c ≫ (picardComponentIsoOfSection x hPic).inv)).val = 0 := by
    rw [picardComponentRepresentableBy_homEquiv_comp_picardComponentIsoOfSection_inv_val,
      toUnit_unit, Category.id_comp, hc]
    exact neg_add_cancel _
  have h : abelMorphismOfDegree f r (picardComponentRepresentableBy f (0 : ℕ)) ≫
      (picardComponentIsoOfSection x hPic).hom = toUnit _ ≫ c := by
    rw [← Iso.eq_comp_inv]
    refine (picardComponentRepresentableBy f (0 : ℕ)).homEquiv.injective (Subtype.ext ?_)
    rw [← Category.id_comp (abelMorphismOfDegree f r _),
      homEquiv_comp_abelMorphismOfDegree_zero_val, Category.assoc,
      picardComponentRepresentableBy_homEquiv_toUnit_comp_val, h₀]
    exact (map_zero ((relativePicardFppfSheaf f).obj.map _).hom).symm
  rw [effectivePicardLocusTranslate_eq_ker_abelMorphismOfDegree_comp x hPic r, h, Over.comp_left,
    Scheme.Hom.ker_comp_of_isIso]

omit [HasPicardComponent f d] in
/-- **In degree zero the translate by the zero class is the origin**: `W_0` is the ideal sheaf of
the unit section of `J`. The hypothesis `hmul` says that the multiplication of `J` is the sum of
classes, as for the Jacobian. -/
theorem effectivePicardLocusTranslate_of_degree_zero_of_val_eq_zero [MonObj J]
    (hmul : ∀ {T : Over (Spec (.of k))} (φ ψ : T ⟶ J),
      hPic.homEquiv (φ * ψ) = hPic.homEquiv φ + hPic.homEquiv ψ)
    {x : 𝟙_ (Over (Spec (.of k))) ⟶ picardComponent f (0 : ℕ)}
    (hx : ((picardComponentRepresentableBy f (0 : ℕ)).homEquiv x).val = 0) :
    effectivePicardLocusTranslate x hPic = η[J].left.ker := by
  refine effectivePicardLocusTranslate_of_degree_zero hPic x _ ?_
  rw [hx, one_eq_one, hPic.homEquiv_one_of_map_mul hmul]
  exact (map_zero ((relativePicardDegreeZeroFppfSheafι f).hom.app _).hom).trans neg_zero.symm

/-- **Translating the section translates the locus**: `W_d - (c + x)` is the inverse image of
`W_d - x` under the translation `a ↦ c + a` of `J`. The section `c + x` of `Picᵈ_{X/k}` is written
as the image of the point `c` of `J` under `a ↦ a + x`, and `hmul` says that the multiplication of
`J` is the sum of classes, as for the Jacobian. -/
theorem effectivePicardLocusTranslate_comp_inv_eq_comap_mulLeft [MonObj J]
    (hmul : ∀ {T : Over (Spec (.of k))} (φ ψ : T ⟶ J),
      hPic.homEquiv (φ * ψ) = hPic.homEquiv φ + hPic.homEquiv ψ)
    (c : 𝟙_ (Over (Spec (.of k))) ⟶ J) :
    effectivePicardLocusTranslate (c ≫ (picardComponentIsoOfSection x hPic).inv) hPic =
      (effectivePicardLocusTranslate x hPic).comap (MonObj.mulLeft c).left := by
  rw [effectivePicardLocusTranslate_eq_comap, effectivePicardLocusTranslate_eq_comap,
    picardComponentIsoOfSection_comp_inv_inv x hPic hmul, Over.comp_left,
    Scheme.IdealSheafData.comap_comp]

/-- **Translating the section translates the locus**: `W_d - (c + x)` is the translate of `W_d - x`
by `-c`, that is, its image under the translation `a ↦ -c + a` of `J`. -/
theorem effectivePicardLocusTranslate_comp_inv_eq_map_mulLeft [GrpObj J]
    (hmul : ∀ {T : Over (Spec (.of k))} (φ ψ : T ⟶ J),
      hPic.homEquiv (φ * ψ) = hPic.homEquiv φ + hPic.homEquiv ψ)
    (c : 𝟙_ (Over (Spec (.of k))) ⟶ J) :
    effectivePicardLocusTranslate (c ≫ (picardComponentIsoOfSection x hPic).inv) hPic =
      (effectivePicardLocusTranslate x hPic).map (MonObj.mulLeft c⁻¹).left := by
  rw [effectivePicardLocusTranslate_comp_inv_eq_comap_mulLeft x hPic hmul]
  simpa only [Functor.mapIso_hom, Functor.mapIso_inv, Over.forget_map, leftTranslation_hom,
    leftTranslation_inv] using ((effectivePicardLocusTranslate x hPic).map_inv_eq_comap_hom
      ((Over.forget _).mapIso (leftTranslation c))).symm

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
