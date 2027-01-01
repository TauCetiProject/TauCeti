/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange.Topology
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Cocycles.BaseChange
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.ParameterScheme.Basic

/-!
# Base change of the parameter scheme of the discretized Weil group

Let `K` be a nonarchimedean local field of residue characteristic `p` and let its discretized Weil
group `W_K⁰` act with open kernel on an affine group `Spec H` of finite type over a ring `k` in
which `p` is invertible. The parameter scheme represents the locally constant crossed cocycles of
`W_K⁰` with values in `Spec H`. Its base change to a `k`-algebra `R` represents those with values in
the base change of `Spec H`, so it is the parameter scheme of the base change of `Spec H`.

For example, let `k = ℤ[1/p]`. Then the parameter schemes of the base changes of `Spec H` to all
`ℤ_ℓ` with `ℓ ≠ p` are the base changes of one parameter scheme over `ℤ[1/p]`.

## Main definitions

* `TauCeti.ClassFieldTheory.WeilDiscretization.pullbackParameterSchemePointsIso`: the functor of
  points of the base change of the parameter scheme.
* `TauCeti.ClassFieldTheory.WeilDiscretization.pullbackParameterSchemeIso`: the base change of the
  parameter scheme is the parameter scheme of the base change.

## Main results

* `exists_comp_pullback_map_ι_eq_pullbackParameterSchemePointsIso_hom_app_iff`, in
  `TauCeti.ClassFieldTheory.WeilDiscretization`: the points of the base change of the finite-wild
  pieces.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open CategoryTheory AlgebraicGeometry ValuativeRel
open TauCeti.CommAlgCat TauCeti.CommHopfAlgCat

namespace TauCeti.ClassFieldTheory.WeilDiscretization

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Δ : Subgroup (tameQuotient K)} {k : Type u} [CommRing k]
  (R : Type u) [CommRing R] [Algebra k R]
  {H : _root_.CommHopfAlgCat.{u} k} {ρ : WeilDiscretization Δ →* Aut H}

variable [Algebra.FiniteType k H] (hp : IsUnit (ringChar 𝓀[K] : k))
  (hρ : IsOpen (ρ.ker : Set (WeilDiscretization Δ)))

/-- **The functor of points of the base change of the parameter scheme.** The points of the base
change to `R` with values in an `R`-algebra are the locally constant crossed cocycles for the base
change of the affine group to `R`. -/
noncomputable def pullbackParameterSchemePointsIso :
    (locallyConstantCocycles (baseChangeAction R ρ)).toFunctor ≅
      (algebraPointsFunctor R).obj
        ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj
          (parameterScheme ρ hp)) :=
  locallyConstantCocyclesBaseChangeIso R ρ ≪≫
    Functor.isoWhiskerLeft (_root_.CommAlgCat.restrictScalars (algebraMap k R))
      (parameterSchemePointsIso hp hρ) ≪≫
    (algebraPointsFunctorBaseChangeIso R (parameterScheme ρ hp)).symm

/-- The point of the base change of the parameter scheme given by a crossed cocycle `c` lies over
the point of the parameter scheme given by `c`, regarded as a crossed cocycle with values in
`Spec H`. -/
-- `simp↓`: otherwise `CategoryTheory.Functor.comp_obj` first rewrites a type on the left.
@[simp↓]
theorem algebraPointsFunctorBaseChangeIso_hom_app_pullbackParameterSchemePointsIso_hom_app
    {A : CommAlgCat.{u} R}
    (c : (locallyConstantCocycles (baseChangeAction R ρ)).toFunctor.obj A) :
    (algebraPointsFunctorBaseChangeIso R (parameterScheme ρ hp)).hom.app A
        ((pullbackParameterSchemePointsIso R hp hρ).hom.app A c) =
      (parameterSchemePointsIso hp hρ).hom.app _
        ((locallyConstantCocyclesBaseChangeIso R ρ).hom.app A c) :=
  -- By definition, the last factor of `pullbackParameterSchemePointsIso` is the inverse of
  -- `algebraPointsFunctorBaseChangeIso`.
  ConcreteCategory.congr_hom
    ((algebraPointsFunctorBaseChangeIso R (parameterScheme ρ hp)).inv_hom_id_app A) _

/-- **The points of the base change of the finite-wild pieces.** The point of the base change of the
parameter scheme given by a crossed cocycle `c` factors through the base change of the piece of `N`
exactly when `c` is trivial on `N`. -/
theorem exists_comp_pullback_map_ι_eq_pullbackParameterSchemePointsIso_hom_app_iff
    {A : CommAlgCat.{u} R}
    (c : (locallyConstantCocycles (baseChangeAction R ρ)).toFunctor.obj A)
    (N : ((wildKer ρ).relOpenNormal)ᵒᵈ) :
    (∃ g, g ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).map
        ((parameterFiltration ρ hp).ι N) =
          (pullbackParameterSchemePointsIso R hp hρ).hom.app A c) ↔
      (N.ofDual : Subgroup (WeilDiscretization Δ)) ≤
        CrossedCocycle.ker (α := pointsAction (baseChangeAction R ρ) A) c.val := by
  refine (((parameterFiltration ρ hp).ι N).exists_comp_pullback_map_eq_iff_exists_comp_eq
    _).trans ?_
  rw [algebraPointsFunctorBaseChangeIso_hom_app_pullbackParameterSchemePointsIso_hom_app]
  refine (exists_comp_ι_eq_parameterSchemePointsIso_hom_app_iff hp hρ _ N).trans ?_
  refine forall₂_congr fun x _ ↦ CrossedCocycle.mem_ker.trans <| .trans ?_
    CrossedCocycle.mem_ker.symm
  -- The values of the two crossed cocycles correspond under an isomorphism of groups.
  rw [coe_locallyConstantCocyclesBaseChangeIso_hom_app_apply]
  exact (cocycleFunctorBaseChangeIso_hom_app_apply R ρ c.val x).congr_left.trans
    (EmbeddingLike.map_eq_one_iff (f := baseChangePointsMulEquiv A H))

/-- **Base change of the parameter scheme.** The base change of the parameter scheme to a
`k`-algebra `R` is the parameter scheme of the base change of the affine group to `R`. -/
noncomputable def pullbackParameterSchemeIso :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k R)))).obj (parameterScheme ρ hp) ≅
      parameterScheme (baseChangeAction R ρ) (by simpa using hp.map (algebraMap k R)) :=
  (pullbackParameterSchemePointsIso R hp hρ).isoOfPointsIso
    (parameterSchemePointsIso _ (isOpen_ker_baseChangeAction R hρ))

/-- The comparison of the base change of the parameter scheme with the parameter scheme of the base
change sends the point given by a crossed cocycle to the point given by the same crossed cocycle. -/
@[simp]
theorem pullbackParameterSchemePointsIso_hom_app_comp_pullbackParameterSchemeIso_hom
    {A : CommAlgCat.{u} R}
    (c : (locallyConstantCocycles (baseChangeAction R ρ)).toFunctor.obj A) :
    dsimp% (pullbackParameterSchemePointsIso R hp hρ).hom.app A c ≫
        (pullbackParameterSchemeIso R hp hρ).hom =
      (parameterSchemePointsIso _ (isOpen_ker_baseChangeAction R hρ)).hom.app A c :=
  Iso.hom_app_comp_isoOfPointsIso_hom _ _ c

/-- The inverse of the comparison `pullbackParameterSchemeIso` sends the point given by a crossed
cocycle to the point given by the same crossed cocycle. -/
@[simp]
theorem parameterSchemePointsIso_hom_app_comp_pullbackParameterSchemeIso_inv
    {A : CommAlgCat.{u} R}
    (c : (locallyConstantCocycles (baseChangeAction R ρ)).toFunctor.obj A) :
    dsimp% (parameterSchemePointsIso (by simpa using hp.map (algebraMap k R))
          (isOpen_ker_baseChangeAction R hρ)).hom.app A c ≫
        (pullbackParameterSchemeIso R hp hρ).inv =
      (pullbackParameterSchemePointsIso R hp hρ).hom.app A c :=
  Iso.hom_app_comp_isoOfPointsIso_inv _ _ c

end TauCeti.ClassFieldTheory.WeilDiscretization
