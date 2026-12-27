/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates

/-!
# The parallelogram law in homogeneous coordinates

Let `G` be a group object of `Over S`, for instance a group scheme over `S`, and let `N` be a line
bundle on `G` whose class satisfies the parallelogram law
(`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw`): for `T`-points `x` and `y` of `G`,
the line bundles `(x y)^*N ⊗ (x / y)^*N ⊗ (1^*N)^{⊗2}` and `(x^*N ⊗ y^*N)^{⊗2}` on `T` are
isomorphic. This file reads the law on homogeneous coordinates
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates`) for a family of sections `s i` of `N`.

Homogeneous coordinates of a point for sections of a line bundle are coordinates for the
pull-backs of the sections along a morphism, and products of homogeneous coordinates are
coordinates for the products of the sections. So, at a point `t` of `T`, the products
`v_{xy} i * v_{x/y} j * v_1 k ^ 2` of homogeneous coordinates of the points `t ≫ x y`,
`t ≫ x / y` and `t ≫ 1` of `G` are homogeneous coordinates of `t` for sections of the first line
bundle, and the squares `(v_x i * v_y j) ^ 2` are homogeneous coordinates of `t` for sections of
the second. An isomorphism between the two carries the first to sections of the second: both
systems are homogeneous coordinates of `t` for sections of one line bundle `Q` on `T`, which
depends neither on `t` nor on the coordinate vectors. By
`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.exists_units_sumElim` the two systems
then fit together after one of them is multiplied by a unit, and along an analytic family of
points of `T` the quotients of the two are analytic
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`).
This is how the parallelogram law for the class of a projective embedding of a complex group
scheme gives the functional equation behind its factor of automorphy.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.exists_isHomogeneousCoordinates`:
  if the class of `N` satisfies the parallelogram law, then for `T`-points `x` and `y` of `G`
  there are a line bundle `Q` on `T` and sections `σ` and `τ` of `Q` such that, at every point
  of `T`, the products `v_{xy} i * v_{x/y} j * v_1 k ^ 2` are homogeneous coordinates for `σ`
  and the squares `(v_x i * v_y j) ^ 2` are homogeneous coordinates for `τ`.

## References

* D. Mumford, *Abelian varieties*, Section 6.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw

universe u

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {N : InvertibleSheaf G.left} {I : Type*}

/-- **The parallelogram law in homogeneous coordinates.** Let `N` be a line bundle on a group
object `G` of `Over S` whose class satisfies the parallelogram law, with sections `s i`, and let
`x` and `y` be `T`-points of `G`. There are a line bundle `Q` on `T` and sections `σ` and `τ` of
`Q` such that, for every point `t` of `T` and vectors `va`, `vb`, `ve`, `vc`, `vd` of homogeneous
coordinates of the points `t ≫ x y`, `t ≫ x / y`, `t ≫ 1`, `t ≫ x` and `t ≫ y` of `G` for the
sections `s`, the products `va i * vb j * ve k ^ 2` are homogeneous coordinates of `t` for the
sections `σ`, and the squares `(vc i * vd j) ^ 2` are homogeneous coordinates of `t` for the
sections `τ`. -/
theorem exists_isHomogeneousCoordinates (hN : (mk N).ParallelogramLaw) (s : I → Γ(N.obj, ⊤))
    {T : Over S} (x y : T ⟶ G) :
    ∃ (Q : InvertibleSheaf T.left) (σ : (I × I) × I → Γ(Q.obj, ⊤)) (τ : I × I → Γ(Q.obj, ⊤)),
      ∀ {T' : Scheme.{u}} (t : T' ⟶ T.left) {va vb ve vc vd : I → Γ(T', ⊤)},
        (t ≫ (x * y).left).IsHomogeneousCoordinates N.obj s va →
        (t ≫ (x / y).left).IsHomogeneousCoordinates N.obj s vb →
        (t ≫ (1 : T ⟶ G).left).IsHomogeneousCoordinates N.obj s ve →
        (t ≫ x.left).IsHomogeneousCoordinates N.obj s vc →
        (t ≫ y.left).IsHomogeneousCoordinates N.obj s vd →
        t.IsHomogeneousCoordinates Q.obj σ (fun p ↦ va p.1.1 * vb p.1.2 * ve p.2 ^ 2) ∧
          t.IsHomogeneousCoordinates Q.obj τ fun p ↦ (vc p.1 * vd p.2) ^ 2 := by
  have key (f : T.left ⟶ G.left) : ∃ (P : InvertibleSheaf T.left)
      (Φ : Γ(N.obj, ⊤) → Γ(P.obj, ⊤)), f.IsSectionLift N.obj P.obj Φ :=
    ⟨(InvertibleSheaf.pullback f).obj N, exists_isSectionLift_iff.2 (pullback_mk f N).symm⟩
  obtain ⟨Pa, Φa, hΦa⟩ := key (x * y).left
  obtain ⟨Pb, Φb, hΦb⟩ := key (x / y).left
  obtain ⟨Pe, Φe, hΦe⟩ := key (1 : T ⟶ G).left
  obtain ⟨Pc, Φc, hΦc⟩ := key x.left
  obtain ⟨Pd, Φd, hΦd⟩ := key y.left
  -- the law, an equation of classes, is an isomorphism `E` between products of the pull-backs
  have h := (parallelogramLaw_iff _).1 hN T x y
  rw [← hΦa.mk_eq_pullback_mk, ← hΦb.mk_eq_pullback_mk, ← hΦe.mk_eq_pullback_mk,
    ← hΦc.mk_eq_pullback_mk, ← hΦd.mk_eq_pullback_mk, ← mk_tensorProduct, ← mk_tensorPow,
    ← mk_tensorProduct, ← mk_tensorProduct, ← mk_tensorPow, mk_eq_mk_iff] at h
  obtain ⟨E⟩ := h
  let e₁ : (Pa.obj ⊗ Pb.obj) ⊗ TauCeti.tensorPow Pe.obj 2 ≅
      ((Pa.tensorProduct Pb).tensorProduct (TauCeti.tensorPow Pe 2)).obj :=
    (InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      tensorIso (InvertibleSheaf.tensorProductObjIso Pa Pb)
        ((SheafOfModules.isInvertible T.left).ι.mapIso (Pe.objTensorPowIso 2)).symm).symm
  let e₂ : TauCeti.tensorPow (Pc.obj ⊗ Pd.obj) 2 ≅
      (TauCeti.tensorPow (Pc.tensorProduct Pd) 2).obj :=
    TauCeti.tensorPowMapIso (InvertibleSheaf.tensorProductObjIso Pc Pd).symm 2 ≪≫
      (SheafOfModules.isInvertible T.left).ι.mapIso ((Pc.tensorProduct Pd).objTensorPowIso 2)
  refine ⟨TauCeti.tensorPow (Pc.tensorProduct Pd) 2, _, _, fun t _ _ _ _ _ ha hb he hc hd ↦
    ⟨(Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff (e₁ ≪≫ E)).2
      (((hΦa.isHomogeneousCoordinates_comp_iff.2 ha).tensorObj
        (hΦb.isHomogeneousCoordinates_comp_iff.2 hb)).tensorObj
          ((hΦe.isHomogeneousCoordinates_comp_iff.2 he).tensorPow 2)),
    (Scheme.Hom.isHomogeneousCoordinates_iso_hom_app_iff e₂).2
      (((hΦc.isHomogeneousCoordinates_comp_iff.2 hc).tensorObj
        (hΦd.isHomogeneousCoordinates_comp_iff.2 hd)).tensorPow 2)⟩⟩

end TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw
