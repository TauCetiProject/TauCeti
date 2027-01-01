/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.GroupLaw
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Subgroup schemes of a base change as subgroups of the base change of `E[N]`

Let `E` be an elliptic curve over `S`, and let `E'` over `T` be its base change along
`f : T ⟶ S`, exhibited by a pullback square `g : E' ⟶ E` carrying zero section to zero section.
The base change `E[N] ×_S T` of the `N`-torsion of `E` is the `N`-torsion of `E'`, and the
canonical morphism `E[N] ×_S T ⟶ E'` (`EllipticCurveGeom.torsionPullbackι`) is a closed immersion
and a homomorphism of group schemes over `T`, with the same ideal sheaf as `E'[N] ⟶ E'`.

A finite locally free subgroup scheme `V(I)` of `E'` of rank `N`, for instance a cyclic subgroup of
order `N`, is killed by `N` (`EllipticCurveGeom.subschemeι_comp_mulBy_of_finrank`) and so lies in
`E'[N]`. Its inverse image in `E[N] ×_S T` is therefore isomorphic to `V(I)` itself: it is a closed
subgroup scheme of the group scheme `E[N] ×_S T` over `T`, finite locally free of constant rank `N`
(`EllipticCurveGeom.comap_torsionPullbackι_of_finrank`), and it determines `I`
(`EllipticCurveGeom.comap_torsionPullbackι_inj`).

These are the conditions under which a subgroup scheme of a base change of `E[N]` is classified
by a point of the Hopf-ideal locus of the relative Grassmannian of `E[N]`
(`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`); this is how the scheme representing
cyclic subgroups of order `N` maps to the parameter scheme of subgroup schemes of `E[N]` of
rank `N`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.torsionPullbackι`: the canonical morphism
  `E[N] ×_S T ⟶ E'`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isPullback_torsionPullbackι`: `E[N] ×_S T` is the
  inverse image of `E[N]` in `E'`, so that `E[N] ×_S T ⟶ E'` is a closed immersion
  (`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isClosedImmersion_torsionPullbackι`).
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.ker_torsionPullbackι`: its image is `E'[N]`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.mul_left_torsionPullbackι`: it is a homomorphism of
  group schemes over `T`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.comap_torsionPullbackι_of_finrank`: the inverse
  image of a finite locally free subgroup scheme of `E'` of rank `N` is a closed subgroup scheme of
  `E[N] ×_S T`, finite locally free of constant rank `N` over `T`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.comap_torsionPullbackι_inj`: a closed subscheme of
  `E'` contained in `E'[N]` is determined by its inverse image in `E[N] ×_S T`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.4 (`[Γ₀(N)]`-structures)
  and §6.5 (the parameter scheme of finite locally free subgroup schemes).
-/

public section

open CategoryTheory Limits AlgebraicGeometry Scheme.IdealSheafData
open scoped CategoryTheory.Obj MonObj

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S T : Scheme.{u}} {E : EllipticCurveGeom S} {E' : EllipticCurveGeom T}
  {g : E'.carrier ⟶ E.carrier} {f : T ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (N : ℕ)

/-- The canonical morphism `E[N] ×_S T ⟶ E'` from the base change of the `N`-torsion of `E` along
`f : T ⟶ S` to a base change `E'` of `E` along `f`: its composite with `g : E' ⟶ E` is the
projection to `E[N]` followed by the inclusion into `E`, and it lies over `T`. -/
noncomputable def torsionPullbackι : pullback (E.torsion N).X.hom f ⟶ E'.carrier :=
  hg.lift (pullback.fst _ _ ≫ (E.torsionι N).left) (pullback.snd _ _) (by
    rw [Category.assoc, torsionι_left_structureMap, pullback.condition])

/-- The morphism `E[N] ×_S T ⟶ E'`, followed by `g : E' ⟶ E`, is the projection to `E[N]` followed
by the inclusion into `E`. -/
@[reassoc (attr := simp)]
theorem torsionPullbackι_comp :
    torsionPullbackι hg N ≫ g = pullback.fst _ _ ≫ (E.torsionι N).left :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism `E[N] ×_S T ⟶ E'` lies over `T`. -/
@[reassoc (attr := simp)]
theorem torsionPullbackι_structureMap :
    torsionPullbackι hg N ≫ E'.structureMap = pullback.snd _ _ :=
  IsPullback.lift_snd _ _ _ _

/-- **`E[N] ×_S T` is the inverse image of `E[N]` in `E'`**: the square formed by the projection
`E[N] ×_S T ⟶ E[N]`, the morphism `E[N] ×_S T ⟶ E'`, the inclusion `E[N] ⟶ E` and `g : E' ⟶ E` is
a pullback square. -/
theorem isPullback_torsionPullbackι :
    IsPullback (pullback.fst _ _) (torsionPullbackι hg N) (E.torsionι N).left g :=
  .of_bot (by simpa [torsionι_left_structureMap] using
      IsPullback.of_hasPullback (E.torsion N).X.hom f)
    (torsionPullbackι_comp hg N).symm hg

/-- **`E[N] ×_S T ⟶ E'` is a closed immersion**, as the base change of the closed immersion
`E[N] ⟶ E` along `g : E' ⟶ E`. -/
instance isClosedImmersion_torsionPullbackι : IsClosedImmersion (torsionPullbackι hg N) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_torsionPullbackι hg N)
    inferInstance

/-- **`E[N] ×_S T ⟶ E'` is compatible with further base change.** Let `E''` over `T'` be a base
change of `E'` along `f' : T' ⟶ T`, through `g' : E'' ⟶ E'`, and hence of `E` along
`f'' = f' ≫ f`, through `g'' = g' ≫ g`. Then `E[N] ×_S T' ⟶ E''`, followed by `g'`, is the morphism
`E[N] ×_S T' ⟶ E[N] ×_S T` over `f'` followed by `E[N] ×_S T ⟶ E'`. -/
@[reassoc]
theorem torsionPullbackι_comp_of_isPullback {T' : Scheme.{u}} {E'' : EllipticCurveGeom T'}
    {g' : E''.carrier ⟶ E'.carrier} {f' : T' ⟶ T} {g'' : E''.carrier ⟶ E.carrier} {f'' : T' ⟶ S}
    (hg' : IsPullback g' E''.structureMap E'.structureMap f')
    (hg'' : IsPullback g'' E''.structureMap E.structureMap f'') (hgg : g' ≫ g = g'')
    (hff : f' ≫ f = f'') :
    torsionPullbackι hg'' N ≫ g' =
      pullback.map _ _ _ _ (𝟙 _) f' (𝟙 _) (by simp) (by simp [hff]) ≫ torsionPullbackι hg N := by
  subst hgg hff
  exact hg.hom_ext (by simp) (by simp [hg'.w])

variable (h0 : E'.zero ≫ g = f ≫ E.zero)

include h0

/-- The identification of `E'[N]` with `E[N] ×_S T`, followed by `E[N] ×_S T ⟶ E'`, is the
inclusion of `E'[N]` into `E'`. -/
@[reassoc (attr := simp)]
theorem isoPullback_hom_torsionPullbackι :
    (isPullback_torsionMap N hg h0).isoPullback.hom ≫ torsionPullbackι hg N =
      (E'.torsionι N).left := by
  refine hg.hom_ext ?_ ?_
  · simp
  · simp [torsionι_left_structureMap]

/-- The morphism `E[N] ×_S T ⟶ E'` is the inclusion of `E'[N]` into `E'`, precomposed with the
identification of `E[N] ×_S T` with `E'[N]`. -/
theorem torsionPullbackι_eq :
    torsionPullbackι hg N =
      (isPullback_torsionMap N hg h0).isoPullback.inv ≫ (E'.torsionι N).left := by
  rw [Iso.eq_inv_comp, isoPullback_hom_torsionPullbackι]

/-- **The image of `E[N] ×_S T ⟶ E'` is `E'[N]`**: the two closed immersions have the same ideal
sheaf. -/
theorem ker_torsionPullbackι : (torsionPullbackι hg N).ker = (E'.torsionι N).left.ker := by
  rw [torsionPullbackι_eq hg N h0, Scheme.Hom.ker_comp_of_isIso]

/-- **`E[N] ×_S T ⟶ E'` is a homomorphism of group schemes over `T`.** It carries the group law of
the base change `E[N] ×_S T` to the addition of `E'`. -/
theorem mul_left_torsionPullbackι :
    μ[(Over.pullback f).obj (E.torsion N).X].left ≫ torsionPullbackι hg N =
      pullback.map _ _ _ _ (torsionPullbackι hg N) (torsionPullbackι hg N) (𝟙 T)
          (by simp) (by simp) ≫
        μ[Over.mk E'.structureMap].left := by
  -- compare after `g`, which is multiplicative and jointly monomorphic with the structure map
  have hE : μ[Over.mk E'.structureMap].left ≫ g =
      pullback.map _ _ _ _ g g f hg.w.symm hg.w.symm ≫ μ[Over.mk E.structureMap].left := by
    simpa only [mul_left] using addition_comp_of_isPullback hg h0
  have hι : μ[(E.torsion N).X].left ≫ (E.torsionι N).left =
      pullback.map _ _ _ _ (E.torsionι N).left (E.torsionι N).left (𝟙 S) (by simp) (by simp) ≫
        μ[Over.mk E.structureMap].left := by
    simpa only [Over.comp_left, Over.tensorHom_left] using
      congrArg CommaMorphism.left (IsMonHom.mul_hom (E.torsionι N))
  refine Over.mul_left_comp_of_mul_left_comp_comp (A := (Over.pullback f).obj (E.torsion N).X)
    (P := Over.mk E'.structureMap) (M := Over.mk E.structureMap) hg.w hE
    (fun h₁ h₂ ↦ hg.hom_ext h₁ h₂) (t := 𝟙 T) (by simp) (torsionPullbackι_comp hg N)
    (u := f) (by simp [torsionι_left_structureMap, pullback.condition]) ?_
  -- the group law of `E[N] ×_S T` is the base change of that of `E[N]`; the instance on the base
  -- change is the one of `Functor.mapGrp`, in which `GroupScheme.pullback_mul_left_fst` is stated
  have hp : μ[(Over.pullback f).obj (E.torsion N).X].left ≫ pullback.fst _ _ =
      pullback.map _ _ _ _ (pullback.fst _ _) (pullback.fst _ _) f pullback.condition.symm
        pullback.condition.symm ≫ μ[(E.torsion N).X].left :=
    GroupScheme.pullback_mul_left_fst (G := (E.torsion N).X) f
  rw [← Category.assoc, hp, Category.assoc, hι, ← Category.assoc, pullback.map_comp]
  congr 1

variable {N} {I : E'.carrier.IdealSheafData}

omit h0 in
/-- The inverse image in `E[N] ×_S T` of a closed subscheme `V(I)` of `E'` is, as a scheme over
`T`, the closed subscheme `V(I)` pulled back along `E[N] ×_S T ⟶ E'`. -/
private theorem comap_torsionPullbackι_subschemeι_snd :
    (I.comap (torsionPullbackι hg N)).subschemeι ≫ pullback.snd (E.torsion N).X.hom f =
      subschemeMap (I.comap (torsionPullbackι hg N)) I (torsionPullbackι hg N)
          (I.le_map_comap _) ≫ I.subschemeι ≫ E'.structureMap := by
  rw [subschemeMap_subschemeι_assoc, torsionPullbackι_structureMap]

/-- The inverse image in `E[N] ×_S T` of a closed subscheme `V(I)` of `E'` contained in `E'[N]`
maps isomorphically onto `V(I)`. -/
private theorem isIso_subschemeMap_comap_torsionPullbackι
    (hI : (E'.torsionι N).left.ker ≤ I) :
    IsIso (subschemeMap (I.comap (torsionPullbackι hg N)) I (torsionPullbackι hg N)
      (I.le_map_comap _)) := by
  -- `V(I) ⟶ E'` factors through the closed immersion `E[N] ×_S T ⟶ E'`
  have hle : (torsionPullbackι hg N).ker ≤ I.subschemeι.ker := by
    rw [ker_torsionPullbackι hg N h0, ker_subschemeι]
    exact hI
  let t := IsClosedImmersion.lift (torsionPullbackι hg N) I.subschemeι hle
  have ht : t ≫ torsionPullbackι hg N = I.subschemeι := IsClosedImmersion.lift_fac _ _ _
  -- so `V(I)` is itself the inverse image of `V(I)` along that monomorphism
  have h₁ : IsPullback (𝟙 _) t I.subschemeι (torsionPullbackι hg N) :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, ht]⟩
  have h₂ := (I.isPullback_comap_subschemeι (torsionPullbackι hg N)).flip
  have hiso := IsPullback.isoIsPullback_hom_fst _ _ h₂ h₁
  rw [Category.comp_id] at hiso
  rw [← hiso]
  infer_instance

/-- **A finite locally free subgroup scheme of `E'` of rank `N` is one of `E[N] ×_S T`.** Let the
closed subscheme `V(I)` of `E'` be a subgroup scheme, finite and flat over `T` of constant rank
`N`, for instance a cyclic subgroup of order `N`. Then its inverse image along
`E[N] ×_S T ⟶ E'` is a closed subgroup scheme of the base change `E[N] ×_S T` over `T`, finite
and flat over `T` of constant rank `N`. -/
theorem comap_torsionPullbackι_of_finrank
    (hgrp : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ E'.structureMap)),
      IsMonHom (Over.homMk I.subschemeι :
        Over.mk (I.subschemeι ≫ E'.structureMap) ⟶ Over.mk E'.structureMap))
    (hfinite : IsFinite (I.subschemeι ≫ E'.structureMap))
    (hflat : Flat (I.subschemeι ≫ E'.structureMap))
    (hN : ∀ s, (I.subschemeι ≫ E'.structureMap).finrank s = N) :
    (∃ _ : GrpObj (Over.mk ((I.comap (torsionPullbackι hg N)).subschemeι ≫
        pullback.snd (E.torsion N).X.hom f)),
      IsMonHom (Over.homMk (I.comap (torsionPullbackι hg N)).subschemeι :
        Over.mk ((I.comap (torsionPullbackι hg N)).subschemeι ≫
          pullback.snd (E.torsion N).X.hom f) ⟶ (Over.pullback f).obj (E.torsion N).X)) ∧
      IsFinite ((I.comap (torsionPullbackι hg N)).subschemeι ≫
        pullback.snd (E.torsion N).X.hom f) ∧
      Flat ((I.comap (torsionPullbackι hg N)).subschemeι ≫ pullback.snd (E.torsion N).X.hom f) ∧
      ∀ x, ((I.comap (torsionPullbackι hg N)).subschemeι ≫
        pullback.snd (E.torsion N).X.hom f).finrank x = N := by
  -- `V(I)` is killed by `N` (Deligne), so it lies in `E'[N]`, the image of `E[N] ×_S T ⟶ E'`
  have := isIso_subschemeMap_comap_torsionPullbackι hg h0
    (ker_torsionι_le_of_subschemeι_comp_mulBy
      (subschemeι_comp_mulBy_of_finrank hgrp hfinite hflat hN))
  refine ⟨GroupScheme.exists_grpObj_isMonHom_comap (G := Over.mk E'.structureMap)
    (G' := (Over.pullback f).obj (E.torsion N).X) (f := 𝟙 T) (by simp)
    ((mul_left_torsionPullbackι hg N h0).trans (by congr 1)) I hgrp, ?_⟩
  rw [comap_torsionPullbackι_subschemeι_snd]
  exact ⟨inferInstance, inferInstance, fun x ↦ by
    rw [Scheme.Hom.finrank_comp_left_of_isIso, hN x]⟩

/-- **A closed subscheme of `E'[N]` is determined by its inverse image in `E[N] ×_S T`.** Two
closed subschemes of `E'` contained in `E'[N]`, such as two cyclic subgroups of order `N`, are equal
exactly when their inverse images along `E[N] ×_S T ⟶ E'` are. -/
theorem comap_torsionPullbackι_inj {I J : E'.carrier.IdealSheafData}
    (hI : (E'.torsionι N).left.ker ≤ I) (hJ : (E'.torsionι N).left.ker ≤ J) :
    I.comap (torsionPullbackι hg N) = J.comap (torsionPullbackι hg N) ↔ I = J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hI' := map_comap_of_isClosedImmersion I (torsionPullbackι hg N)
  have hJ' := map_comap_of_isClosedImmersion J (torsionPullbackι hg N)
  rw [ker_torsionPullbackι hg N h0, sup_eq_left.mpr hI] at hI'
  rw [ker_torsionPullbackι hg N h0, sup_eq_left.mpr hJ] at hJ'
  rw [← hI', ← hJ', h]

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
