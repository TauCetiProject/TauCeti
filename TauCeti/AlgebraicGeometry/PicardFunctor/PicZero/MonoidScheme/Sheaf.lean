/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.FpqcDescent
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# Fpqc descent for `Pic⁰` of a monoid scheme

Let `G` be a monoid scheme over `S`. A rigidified class on `G_T = T ×_S G` lies in `Pic⁰(T)` when
its restrictions to the geometric fibres of `G_T ⟶ T` have trivial Mumford class. If line bundles
rigidified along the unit section have no nontrivial automorphisms, then triviality of the Mumford
class descends along fpqc covers of the base
(`mumfordClass_mk_pullback_snd_eq_one_iff_of_hasTrivialRigidifiedAutomorphisms`). Over a field this
applies to every field extension. So, if the geometric fibres of `G` have this rigidity property,
membership in `Pic⁰` can be checked after pullback along any jointly surjective family of test
schemes, with no flatness
(`TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective`), and `Pic⁰` is a
subsheaf of the rigidified Picard functor as soon as the latter is a sheaf. For the fpqc topology
both conditions hold when line bundles rigidified along the unit section of `G` have no nontrivial
automorphisms, over any base change.

The geometric fibres of `G` have the rigidity property for instance if they are integral,
universally closed and quasi-separated
(`TauCeti.AlgebraicGeometry.hasTrivialRigidifiedAutomorphisms_of_universallyClosed`).

So a morphism from a scheme to `Pic⁰` may be constructed on an fpqc cover, if it agrees on the
overlaps.

## Main results

* `TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective`: membership in `Pic⁰`
  is local for jointly surjective families.
* `TauCeti.GroupScheme.isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor`:
  `Pic⁰` is a sheaf, for a topology whose covers are jointly surjective, if the rigidified Picard
  functor is.
* `isSheaf_rigidifiedPicardZeroFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms`:
  `Pic⁰` is an fpqc sheaf if rigidified line bundles have no nontrivial automorphisms.
* `TauCeti.GroupScheme.isSheaf_rigidifiedPicardZeroFunctor_fpqc`: `Pic⁰` is an fpqc sheaf for a
  proper flat monoid scheme with geometrically reduced and geometrically connected fibres over a
  locally Noetherian base.

## References

* D. Mumford, *Abelian Varieties*, §8 and §13.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Theorem 9.2.5 and Section 9.5.
* The passage from membership on jointly surjective families, through the sheaf criterion for
  subfunctors, to the case of trivial rigidified automorphisms follows the parallel construction for
  the degree-zero Picard functor of a family of curves, in
  `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.BaseChange` and
  `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Descent`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe v u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

section GeometricFibers

variable (hRigid : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
    HasTrivialRigidifiedAutomorphisms (pullback.fst x G.hom)
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk x))
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk x)))

include hRigid

/-- **Membership in `Pic⁰` is local for jointly surjective families.** Suppose that rigidified line
bundles on the geometric fibres of `G` have no nontrivial automorphisms. If the pullbacks of a
rigidified class on `G_T` to a jointly surjective family of test schemes over `T` are
translation-invariant, then so is the class. -/
theorem mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective {T : Over S}
    {I : Type v} {U : I → Over S} (g : ∀ i, U i ⟶ T)
    (hg : ∀ t : T.left, ∃ i, t ∈ Set.range (g i).left)
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : ∀ i, RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ (g i)) a ∈
        rigidifiedPicardZeroSubgroup G (U i)) :
    a ∈ rigidifiedPicardZeroSubgroup G T := by
  refine (mem_rigidifiedPicardZeroSubgroup_iff G).mpr fun Ω _ _ t ↦ ?_
  -- `t` and a member of the family through its image have a common geometric point `z`
  obtain ⟨i, u, hu⟩ := hg (t (IsLocalRing.closedPoint Ω))
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hu.symm
  let z' := (pullback t (g i).left).fromSpecAlgebraicClosure z
  let b := z' ≫ pullback.fst t (g i).left
  have h := (mem_rigidifiedPicardZeroSubgroup_iff G).mp (ha i) _ (z' ≫ pullback.snd _ _)
  rw [RigidifiedLineBundleClass.toLineBundleClass_pullback, LineBundleClass.pullback_comp,
    fiberToBaseChange_comp_baseChangeMap, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_congrHom_eq_one_iff,
    show (z' ≫ pullback.snd _ _) ≫ (g i).left = b ≫ t by simp [b, pullback.condition],
    ← mumfordClass_pullback_congrHom_eq_one_iff (Category.assoc b t T.hom).symm,
    LineBundleClass.pullback_comp] at h
  -- so the Mumford class on the fibre over `t` becomes trivial over the field of definition of `z'`
  refine (mumfordClass_mk_pullback_snd_eq_one_iff_of_hasTrivialRigidifiedAutomorphisms
    (G := Over.mk (pullback.fst (t ≫ T.hom) G.hom)) (hRigid Ω (t ≫ T.hom)) b).mp ?_
  rw [← mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  convert h using 3
  apply pullback.hom_ext <;> simp [fiberToBaseChange]

/-- Suppose that rigidified line bundles on the geometric fibres of `G` have no nontrivial
automorphisms. For a topology whose covering sieves are jointly surjective, `Pic⁰` is a sheaf if the
rigidified Picard functor is one. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor
    {J : GrothendieckTopology Scheme.{u}} (hJ : J ≤ Scheme.jointlySurjectiveTopology)
    (h : Presheaf.IsSheaf (J.over S)
      (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))) :
    Presheaf.IsSheaf (J.over S) (rigidifiedPicardZeroFunctor G) := by
  let i := Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat)
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)] at h ⊢
  -- identify `Pic⁰` with the range of its inclusion
  refine (Presheaf.isSheaf_of_iso_iff (asIso (Subfunctor.toRange i))).mpr ?_
  rw [isSheaf_iff_isSheaf_of_type] at h ⊢
  refine (Subfunctor.isSheaf_iff _ h).mpr fun T c hc ↦ ?_
  rw [GrothendieckTopology.mem_over_iff] at hc
  choose Y g hgc hg using fun t ↦
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).mp (hJ _ hc) t
  let U (t : T.unop.left) : Over S := Over.mk (g t ≫ T.unop.hom)
  refine ⟨rigidifiedPicardZeroFunctor.mk G c ?_, rigidifiedPicardZeroFunctorι_app_mk G _ _⟩
  refine mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective G hRigid
    (fun t ↦ (Over.homMk (g t) : U t ⟶ T.unop)) (fun t ↦ ⟨t, hg t⟩) fun t ↦ ?_
  obtain ⟨d, hd⟩ := (Sieve.overEquiv_iff _ _).mp (hgc t)
  have hd' := hd.trans (rigidifiedPicardFunctor_map_apply _ _ _ _ _)
  exact hd' ▸ rigidifiedPicardZeroFunctorι_app_mem G d

end GeometricFibers

/-- **`Pic⁰` is an fpqc sheaf** when line bundles rigidified along the unit section have no
nontrivial automorphisms. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms
    (h : HasTrivialRigidifiedAutomorphisms G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardZeroFunctor G) :=
  isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor G
    (fun _ _ _ x ↦ h.of_isPullback (IsPullback.of_hasPullback x G.hom).flip _ _)
    (fun _ _ hR ↦ (Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).mpr
      (TauCeti.AlgebraicGeometry.Scheme.exists_mem_range_of_mem_fpqcTopology hR))
    (isSheaf_rigidifiedPicardFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms _ _ _ h)

/-- **`Pic⁰` is an fpqc sheaf** for a proper flat monoid scheme with geometrically reduced and
geometrically connected fibres over a locally Noetherian base, for instance an abelian variety over
a field. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_fpqc [IsLocallyNoetherian S] [IsProper G.hom]
    [Flat G.hom] [GeometricallyReduced G.hom] [GeometricallyConnected G.hom] :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardZeroFunctor G) :=
  isSheaf_rigidifiedPicardZeroFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms G
    (hasTrivialRigidifiedAutomorphisms_of_surjective_appTop _ _ _ fun V ↦
      (G.hom.appTop_pullback_fst_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
        V.hom).surjective)

end TauCeti.GroupScheme
