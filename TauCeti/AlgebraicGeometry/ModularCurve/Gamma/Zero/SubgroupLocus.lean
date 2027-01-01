/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.SubgroupPullback
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.UniversalSubgroup.Points
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Representability
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# `[Γ₀(N)]`-structures as points of the parameter scheme of subgroups of `E[N]`

Let `X = (E/S)` be an object of `Ell/B` and `N ≠ 0`. The `N`-torsion `E[N]` is a finite group
scheme over `S`, so the relative Grassmannian of rank-`N` quotients of its Hopf algebra contains
the closed Hopf-ideal locus `L = ModuliProblem.torsionSubgroupLocus N X`: a `T`-point of `L` over
`S` is a closed subgroup scheme of `E[N] ×_S T`, finite locally free of constant rank `N` over `T`
(`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`). So `L` is the parameter scheme of the
finite locally free subgroup schemes of rank `N` of the base changes of `E[N]` (Katz–Mazur, §6.5).

A `[Γ₀(N)]`-structure on a base change `Y = (E'/T)` of `X`, along an arrow `f : Y ⟶ X` of `Ell/B`,
is a cyclic subgroup of `E'` of order `N`. It lies in `E'[N] = E[N] ×_S T`, and so gives a point
of `L` over `f.base : T ⟶ S` (`ModuliProblem.gammaZeroToSubgroupLocus`). This point is natural in
`Y` (`ModuliProblem.gammaZeroToSubgroupLocus_comp`) and it determines the cyclic subgroup
(`ModuliProblem.gammaZeroToSubgroupLocus_injective`): the `[Γ₀(N)]`-structures on the base
changes of `E` form a subfunctor of the functor of points of `L`.

For relative-representability data `D` of `[Γ₀(N)]`, the point of `L` attached to the universal
cyclic subgroup is a morphism `ModuliProblem.gammaZeroRepToSubgroupLocus D X` over `S` from the
scheme `D.rep X` representing the cyclic subgroups of order `N` of the base changes of `E` to `L`.
It is a monomorphism (`ModuliProblem.mono_gammaZeroRepToSubgroupLocus`). Where `N` is invertible
on `B`, the scheme `D.rep X` is finite over `S` and `L` is separated over `S`, so it is a closed
immersion (`ModuliProblem.isClosedImmersion_gammaZeroRepToSubgroupLocus_left`): the scheme of
cyclic subgroups of order `N` of `E` is a closed subscheme of the parameter scheme of the finite
locally free subgroup schemes of rank `N` of `E[N]`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.torsionSubgroupLocus N X`: the Hopf-ideal locus of
  rank `N` of `E[N]`, as a scheme over the base of `X = (E/S)`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroToSubgroupLocus f c`: the point of this locus
  classifying a `[Γ₀(N)]`-structure `c` on the source of an arrow `f` with target `X`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroRepToSubgroupLocus D X`: the morphism to this
  locus from the scheme representing `[Γ₀(N)]`-structures on base changes of `X`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroToSubgroupLocus_eq_iff`: the point classifying
  a cyclic subgroup is the one along which the universal subgroup pulls back to it.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroToSubgroupLocus_comp`: naturality.
* `TauCeti.AlgebraicGeometry.ModuliProblem.gammaZeroToSubgroupLocus_injective`: a cyclic subgroup is
  determined by the point it classifies.
* `TauCeti.AlgebraicGeometry.ModuliProblem.mono_gammaZeroRepToSubgroupLocus` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.isClosedImmersion_gammaZeroRepToSubgroupLocus_left`: the
  scheme of cyclic subgroups of order `N` is a subobject, and where `N` is invertible a closed
  subscheme, of the parameter scheme of subgroup schemes of rank `N` of `E[N]`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.4 (the moduli problem
  `[Γ₀(N)]`) and §6.5 (the parameter scheme of finite locally free subgroup schemes).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}} {N : ℕ} [NeZero N]

variable (N) in
/-- **The parameter scheme of subgroup schemes of rank `N` of `E[N]`.** For an object `X = (E/S)`
of `Ell/B`, the closed Hopf-ideal locus of the relative Grassmannian of rank-`N` quotients of the
Hopf algebra of the finite group scheme `E[N]`, as a scheme over `S`. Its points over `T ⟶ S` are
the closed subgroup schemes of `E[N] ×_S T` which are finite locally free of constant rank `N`
over `T` (`CategoryTheory.Over.grassmannianHopfIdealLocusHomEquiv`). -/
noncomputable abbrev torsionSubgroupLocus (X : EllObj B) : Over X.base :=
  Over.mk (((X.curve.torsion N).X.grassmannianHopfIdealLocus N).subschemeι ≫
    Scheme.Modules.grassmannianToBase _ N)

/-- The parameter scheme of subgroup schemes of rank `N` of `E[N]` is separated over the base. -/
instance isSeparated_torsionSubgroupLocus_hom (X : EllObj B) :
    IsSeparated (torsionSubgroupLocus N X).hom := by
  dsimp only [torsionSubgroupLocus, Over.mk_hom]
  infer_instance

section Point

variable {X Y : EllObj B}

/-- **The point of the subgroup locus classifying a cyclic subgroup.** For an arrow `f : Y ⟶ X` of
`Ell/B` from `Y = (E'/T)` to `X = (E/S)` and a `[Γ₀(N)]`-structure `c` on `Y`, the point of the
parameter scheme of subgroup schemes of rank `N` of `E[N]` over `f.base : T ⟶ S`
(`ModuliProblem.gammaZeroToSubgroupLocus_hom`) which classifies the cyclic subgroup `c`, viewed as
a subgroup scheme of `E'[N] = E[N] ×_S T` (`ModuliProblem.gammaZeroToSubgroupLocus_eq_iff`). -/
noncomputable def gammaZeroToSubgroupLocus (f : Y ⟶ X) (c : (gammaZero B N).obj (op Y)) :
    Y.base ⟶ (torsionSubgroupLocus N X).left :=
  (((X.curve.torsion N).X.grassmannianHopfIdealLocusHomEquiv N f.base).symm
    ⟨(gammaZeroEquiv Y c).val.comap (EllipticCurveGeom.torsionPullbackι f.isPullback N),
      EllipticCurveGeom.exists_grpObj_isMonHom_comap_torsionPullbackι f.isPullback f.zero_total
        (gammaZeroEquiv Y c).property.exists_grpObj_isMonHom,
      EllipticCurveGeom.finiteLocallyFree_comap_torsionPullbackι f.isPullback f.zero_total
        (gammaZeroEquiv Y c).property.exists_grpObj_isMonHom (gammaZeroEquiv Y c).property.isFinite
        (gammaZeroEquiv Y c).property.flat (gammaZeroEquiv Y c).property.finrank_eq⟩).val

/-- The point of the subgroup locus classifying a cyclic subgroup lies over the morphism of bases
of the arrow. -/
@[reassoc (attr := simp)]
theorem gammaZeroToSubgroupLocus_hom (f : Y ⟶ X) (c : (gammaZero B N).obj (op Y)) :
    gammaZeroToSubgroupLocus f c ≫ ((X.curve.torsion N).X.grassmannianHopfIdealLocus N).subschemeι ≫
      Scheme.Modules.grassmannianToBase _ N = f.base :=
  (((X.curve.torsion N).X.grassmannianHopfIdealLocusHomEquiv N f.base).symm _).property

/-- **Characterisation of the classifying point.** A point `s` of the subgroup locus of `E[N]`
over `f.base : T ⟶ S` is the one classifying a cyclic subgroup `V(I)` of `E'` exactly when the
universal subgroup scheme over the locus pulls back along `s` to the inverse image of `V(I)` in
`E[N] ×_S T`. -/
theorem gammaZeroToSubgroupLocus_eq_iff (f : Y ⟶ X) (c : (gammaZero B N).obj (op Y))
    (s : Y.base ⟶ (torsionSubgroupLocus N X).left)
    (hs : s ≫ (torsionSubgroupLocus N X).hom = f.base) :
    gammaZeroToSubgroupLocus f c = s ↔
      ((X.curve.torsion N).X.grassmannianHopfIdealLocusFamilyToGrp N).left.ker.comap
          (pullback.map _ f.base _ _ (𝟙 _) s (𝟙 _) (by simp) ((Category.comp_id _).trans hs.symm)) =
        (gammaZeroEquiv Y c).val.comap (EllipticCurveGeom.torsionPullbackι f.isPullback N) :=
  Subtype.ext_iff.symm.trans
    (Over.grassmannianHopfIdealLocusHomEquiv_symm_apply_eq_iff (G := (X.curve.torsion N).X)
      f.base _ ⟨s, hs⟩)

/-- The universal subgroup scheme over the subgroup locus of `E[N]` pulls back, along the point
classifying a cyclic subgroup `V(I)` of `E'`, to the inverse image of `V(I)` in `E[N] ×_S T`. -/
theorem comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_gammaZeroToSubgroupLocus (f : Y ⟶ X)
    (c : (gammaZero B N).obj (op Y)) :
    ((X.curve.torsion N).X.grassmannianHopfIdealLocusFamilyToGrp N).left.ker.comap
        (pullback.map _ f.base _ _ (𝟙 _) (gammaZeroToSubgroupLocus f c) (𝟙 _) (by simp)
          ((Category.comp_id _).trans (gammaZeroToSubgroupLocus_hom f c).symm)) =
      (gammaZeroEquiv Y c).val.comap (EllipticCurveGeom.torsionPullbackι f.isPullback N) :=
  (gammaZeroToSubgroupLocus_eq_iff f c _ (gammaZeroToSubgroupLocus_hom f c)).mp rfl

/-- **A cyclic subgroup is determined by the point of the subgroup locus it classifies.** -/
theorem gammaZeroToSubgroupLocus_injective (f : Y ⟶ X) :
    Function.Injective (gammaZeroToSubgroupLocus (N := N) f) := by
  intro c c' h
  -- both cyclic subgroups are the pull-back of the universal subgroup along the same point
  have h' := ((gammaZeroToSubgroupLocus_eq_iff f c _ (gammaZeroToSubgroupLocus_hom f c')).mp
    h).symm.trans
      (comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_gammaZeroToSubgroupLocus f c')
  exact (gammaZeroEquiv Y).injective <| Subtype.ext <|
    (EllipticCurveGeom.comap_torsionPullbackι_inj f.isPullback f.zero_total
      (gammaZeroEquiv Y c).property.ker_torsionι_le
      (gammaZeroEquiv Y c').property.ker_torsionι_le).mp h'

/-- **The classifying point is natural.** For arrows `h : Z ⟶ Y` and `f : Y ⟶ X` of `Ell/B`, the
point classifying the pull-back along `h` of a cyclic subgroup `c` on `Y` is the point classifying
`c`, precomposed with the morphism of bases of `h`. -/
theorem gammaZeroToSubgroupLocus_comp {Z : EllObj B} (h : Z ⟶ Y) (f : Y ⟶ X)
    (c : (gammaZero B N).obj (op Y)) :
    gammaZeroToSubgroupLocus (h ≫ f) ((gammaZero B N).map h.op c) =
      h.base ≫ gammaZeroToSubgroupLocus f c := by
  rw [gammaZeroToSubgroupLocus_eq_iff _ _ _ (by simp), gammaZeroEquiv_map,
    ← Scheme.IdealSheafData.comap_comp,
    EllipticCurveGeom.torsionPullbackι_comp_of_isPullback f.isPullback N h.isPullback
      (h ≫ f).isPullback rfl rfl,
    Scheme.IdealSheafData.comap_comp,
    ← comap_ker_grassmannianHopfIdealLocusFamilyToGrp_left_gammaZeroToSubgroupLocus f c]
  -- this is the naturality of the points of the Hopf-ideal locus, stated over `h.base ≫ f.base`,
  -- which is `(h ≫ f).base` by definition (`EllObj.comp_base`); as it occurs in the type of the
  -- ideal sheaves, the two are identified by `exact` rather than rewritten
  have h' := Over.grassmannianHopfIdealLocusHomEquiv_comp_coe (G := (X.curve.torsion N).X) (k := N)
    f.base h.base ⟨gammaZeroToSubgroupLocus f c, gammaZeroToSubgroupLocus_hom f c⟩
  rw [Over.grassmannianHopfIdealLocusHomEquiv_apply_coe,
    Over.grassmannianHopfIdealLocusHomEquiv_apply_coe] at h'
  exact h'

end Point

section Rep

variable (D : (gammaZero B N).RelRepData) (X : EllObj B)

/-- **The scheme of cyclic subgroups maps to the parameter scheme of subgroups of `E[N]`.** For
relative-representability data `D` of `[Γ₀(N)]` and `X = (E/S)`, the morphism over `S` from the
scheme `D.rep X` representing the cyclic subgroups of order `N` of the base changes of `E` to the
parameter scheme of the subgroup schemes of rank `N` of `E[N]`, classifying the universal cyclic
subgroup (`ModuliProblem.comp_gammaZeroRepToSubgroupLocus_left`). -/
noncomputable def gammaZeroRepToSubgroupLocus : D.rep X ⟶ torsionSubgroupLocus N X :=
  Over.homMk (gammaZeroToSubgroupLocus (X.baseChangeFunctorHom (D.rep X)) (D.universal X))
    ((gammaZeroToSubgroupLocus_hom _ _).trans (EllObj.baseChangeFunctorHom_base _))

variable {X}

/-- **The morphism to the subgroup locus classifies cyclic subgroups.** For `t : T ⟶ D.rep X`,
the composite of `t` with `D.rep X ⟶ L` is the point of `L` classifying the cyclic subgroup on
`E_T` which corresponds to `t`. -/
theorem comp_gammaZeroRepToSubgroupLocus_left {T : Over X.base} (t : T ⟶ D.rep X) :
    t.left ≫ (gammaZeroRepToSubgroupLocus D X).left =
      gammaZeroToSubgroupLocus (X.baseChangeFunctorHom T) ((D.representableBy X).homEquiv t) := by
  rw [← D.map_baseChangeFunctor_map_universal t]
  have h := gammaZeroToSubgroupLocus_comp (X.baseChangeFunctor.map t)
    (X.baseChangeFunctorHom (D.rep X)) (D.universal X)
  rw [EllObj.baseChangeFunctor_map_baseChangeFunctorHom] at h
  rw [h, EllObj.baseChangeFunctor_map_base]
  -- the morphism of schemes underlying `gammaZeroRepToSubgroupLocus` is the classifying point
  rfl

/-- **The scheme of cyclic subgroups is a subobject of the subgroup locus of `E[N]`**: the morphism
`D.rep X ⟶ L` is a monomorphism of schemes over `S`, since a cyclic subgroup is determined by the
subgroup scheme of `E[N]` it defines. -/
instance mono_gammaZeroRepToSubgroupLocus : Mono (gammaZeroRepToSubgroupLocus D X) := by
  refine ⟨fun {T} a b hab ↦ (D.representableBy X).homEquiv.injective ?_⟩
  apply gammaZeroToSubgroupLocus_injective (X.baseChangeFunctorHom T)
  rw [← comp_gammaZeroRepToSubgroupLocus_left, ← comp_gammaZeroRepToSubgroupLocus_left,
    ← Over.comp_left, ← Over.comp_left, hab]

/-- **Where `N` is invertible, the scheme of cyclic subgroups is a closed subscheme of the subgroup
locus of `E[N]`.** If `N` is invertible on `B`, the morphism `D.rep X ⟶ L` from the scheme
representing the cyclic subgroups of order `N` of the base changes of `E` to the parameter scheme
of the subgroup schemes of rank `N` of `E[N]` is a closed immersion. -/
theorem isClosedImmersion_gammaZeroRepToSubgroupLocus_left
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) :
    IsClosedImmersion (gammaZeroRepToSubgroupLocus D X).left := by
  have : IsFinite (D.rep X).hom :=
    (RelRepData.hasProperty_iff D).mp ((RelRepData.hasProperty_congr _ D @IsFinite).mp
      (hasProperty_isFinite_gammaZeroRelRepData B N hN)) X
  exact Over.Hom.isClosedImmersion_left _

end Rep

end ModuliProblem

end TauCeti.AlgebraicGeometry
