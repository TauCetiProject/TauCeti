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
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Fpqc descent for `Pic⁰` of a monoid scheme

Let `G` be a monoid scheme over `S`. A rigidified class on `G_T = T ×_S G` lies in `Pic⁰(T)` when
its restrictions to the geometric fibres of `G_T ⟶ T` have trivial Mumford class. If line bundles
rigidified along the unit section have no nontrivial automorphisms, then triviality of the Mumford
class descends along fpqc covers of the base
(`mumfordClass_mk_pullback_snd_eq_one_iff_of_hasTrivialRigidifiedAutomorphisms`). Over a field this
applies to every field extension. So, if the geometric fibres of `G_T ⟶ T` have this rigidity
property, membership in `Pic⁰(T)` can be checked after pullback along any jointly surjective family
of schemes over `T`, with no flatness
(`TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective`). If all geometric
fibres of `G` have it, `Pic⁰` is a subsheaf of the rigidified Picard functor as soon as the latter
is a sheaf, for any topology on the schemes over `S`. For the fpqc topology both conditions hold
when line bundles rigidified along the unit section of `G` have no nontrivial automorphisms, over
any base change.

The geometric fibres of `G` have the rigidity property for instance if they are integral,
universally closed and quasi-separated
(`TauCeti.AlgebraicGeometry.hasTrivialRigidifiedAutomorphisms_of_universallyClosed`).

So a morphism from a scheme to `Pic⁰` may be constructed on an fpqc cover, if it agrees on the
overlaps.

## Main results

* `TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective`: membership in `Pic⁰`
  is local for jointly surjective families.
* `TauCeti.GroupScheme.isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor`:
  `Pic⁰` is a sheaf, for any topology on the schemes over `S`, if the rigidified Picard functor is.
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

/-- **Membership in `Pic⁰` is local for jointly surjective families.** Suppose that rigidified line
bundles on the geometric fibres of `G_T ⟶ T` have no nontrivial automorphisms. If the pullbacks of a
rigidified class on `G_T` to a jointly surjective family of test schemes over `T` are
translation-invariant, then so is the class. -/
theorem mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective {T : Over S}
    (hRigid : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
      HasTrivialRigidifiedAutomorphisms (pullback.fst (t ≫ T.hom) G.hom)
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
          (Over.mk (t ≫ T.hom)))
        (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)
          (Over.mk (t ≫ T.hom))))
    {I : Type v} {U : I → Over S} (g : ∀ i, U i ⟶ T)
    (hg : ∀ t : T.left, ∃ i, t ∈ Set.range (g i).left)
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : ∀ i, RigidifiedLineBundleClass.pullback
      (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ (g i)) a ∈
        rigidifiedPicardZeroSubgroup G (U i)) :
    a ∈ rigidifiedPicardZeroSubgroup G T := by
  refine (mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mem G).mpr fun Ω _ _ t ↦ ?_
  -- `t` and a member of the family through its image have a common geometric point `z`
  obtain ⟨i, u, hu⟩ := hg (t (IsLocalRing.closedPoint Ω))
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hu.symm
  let z' := (pullback t (g i).left).fromSpecAlgebraicClosure z
  let b := z' ≫ pullback.fst t (g i).left
  have hb : (z' ≫ pullback.snd _ _) ≫ (g i).left = b ≫ t := by simp [b, pullback.condition]
  have h := (mumfordClass_fiber_pullback_eq_one_iff G (g i) (z' ≫ pullback.snd _ _) a).mp
    ((mem_rigidifiedPicardZeroSubgroup_iff G).mp (ha i) _ _)
  rw [hb] at h
  -- so the Mumford class on the fibre over `t` becomes trivial over the field of definition of `z'`
  -- (the unit section of that fibre is by definition the base change of the unit section of `G`)
  refine (mem_rigidifiedPicardZeroSubgroup_mk_iff G _ _).mpr ?_
  refine (mumfordClass_mk_pullback_snd_eq_one_iff_of_hasTrivialRigidifiedAutomorphisms
    (G := Over.mk (pullback.fst (t ≫ T.hom) G.hom)) (hRigid Ω t) b).mp ?_
  -- the base change along `b` of the fibre over `t` is the fibre over `b ≫ t`
  refine (mumfordClass_pullback_fiberToBaseChange_eq_one_iff_pullback_snd (t ≫ T.hom) b _).mp ?_
  exact (mumfordClass_fiber_pullback_eq_one_iff G
    (Over.homMk t : Over.mk (t ≫ T.hom) ⟶ T) b a).mpr h

/-! By definition, `rigidifiedPicardFunctor _ _ _ ⋙ forget CommGrpCat` has the same sections and
restriction maps as the rigidified Picard functor, and its sections over `T` are the rigidified
classes on `G_T`. The next two lemmas use this to describe the range of `Pic⁰` in this presheaf of
types in terms of rigidified classes, and so does the proof of the sheaf criterion. -/

/-- A rigidified class on `G_T` is a section of the range of the inclusion of `Pic⁰`, as a morphism
of presheaves of types, exactly when it is translation-invariant. -/
private lemma mem_range_rigidifiedPicardZeroFunctorι_iff {T : (Over S)ᵒᵖ}
    (c : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop)) :
    c ∈ (Subfunctor.range
        (Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat))).obj T ↔
      c ∈ rigidifiedPicardZeroSubgroup G T.unop :=
  ⟨fun ⟨d, hd⟩ ↦ hd ▸ rigidifiedPicardZeroFunctorι_app_mem G d,
    fun hc ↦ ⟨rigidifiedPicardZeroFunctor.mk G c hc, rigidifiedPicardZeroFunctorι_app_mk G c hc⟩⟩

/-- The sieve along which a rigidified class on `G_T` restricts to a section of the range of `Pic⁰`
consists of the morphisms along which its pullback is translation-invariant. -/
private lemma sieveOfSection_range_rigidifiedPicardZeroFunctorι_iff {T : (Over S)ᵒᵖ}
    (c : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    {W : Over S} (g : W ⟶ T.unop) :
    (Subfunctor.range (Functor.whiskerRight (rigidifiedPicardZeroFunctorι G)
        (forget CommGrpCat))).sieveOfSection c g ↔
      RigidifiedLineBundleClass.pullback
          (baseChangeSection_comp_baseChangeMap G.hom η[G].left _ g) c ∈
        rigidifiedPicardZeroSubgroup G W := by
  rw [← rigidifiedPicardFunctor_map_apply _ _ _ g.op]
  exact (Subfunctor.sieveOfSection_apply _ _ _ _).to_iff.trans
    (mem_range_rigidifiedPicardZeroFunctorι_iff G _)

/-- Suppose that rigidified line bundles on the geometric fibres of `G` have no nontrivial
automorphisms. For any topology on the schemes over `S`, `Pic⁰` is a sheaf if the rigidified Picard
functor is one. The covering sieves need not be jointly surjective: if the pullback of a covering
sieve to a geometric point has only empty members, then the sheaf condition for the rigidified
Picard functor makes every class over this point trivial. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor
    (hRigid : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S),
      HasTrivialRigidifiedAutomorphisms (pullback.fst x G.hom)
        (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk x))
        (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk x)))
    {J : GrothendieckTopology (Over S)}
    (h : Presheaf.IsSheaf J
      (rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))) :
    Presheaf.IsSheaf J (rigidifiedPicardZeroFunctor G) := by
  let i := Functor.whiskerRight (rigidifiedPicardZeroFunctorι G) (forget CommGrpCat)
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommGrpCat)] at h ⊢
  -- identify `Pic⁰` with the range of its inclusion
  refine (Presheaf.isSheaf_of_iso_iff (asIso (Subfunctor.toRange i))).mpr ?_
  rw [isSheaf_iff_isSheaf_of_type] at h ⊢
  refine (Subfunctor.isSheaf_iff _ h).mpr fun T
    (c : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop)) hc ↦
    (mem_range_rigidifiedPicardZeroFunctorι_iff G c).mpr ?_
  refine (mem_rigidifiedPicardZeroSubgroup_iff_forall_pullback_mem G).mpr fun Ω _ _ t ↦ ?_
  let t' : Over.mk (t ≫ T.unop.hom) ⟶ T.unop := Over.homMk t
  by_cases hW : ∃ (W : Over S) (g : W ⟶ Over.mk (t ≫ T.unop.hom)),
      ((Subfunctor.range i).sieveOfSection c).pullback t' g ∧ Nonempty W.left
  · -- a nonempty scheme over `Spec Ω` surjects onto it, because `Spec Ω` has only one point
    obtain ⟨W, g, hg, ⟨w⟩⟩ := hW
    have : Subsingleton (Over.mk (t ≫ T.unop.hom)).left :=
      inferInstanceAs (Subsingleton (Spec (.of Ω)))
    refine mem_rigidifiedPicardZeroSubgroup_of_jointlySurjective G (fun Ω _ _ t ↦ hRigid Ω _)
      (fun _ : Unit ↦ g) (fun x ↦ ⟨(), w, Subsingleton.elim _ _⟩) fun _ ↦ ?_
    rw [RigidifiedLineBundleClass.pullback_comp (baseChangeMap_comp G.hom g t').symm
      (Over.comp_left g t').symm]
    exact (sieveOfSection_range_rigidifiedPicardZeroFunctorι_iff G c _).mp hg
  · -- if all members of the sieve over `Spec Ω` are empty, the class is trivial on each of them
    push Not at hW
    convert (rigidifiedPicardZeroSubgroup G (Over.mk (t ≫ T.unop.hom))).one_mem
    -- the sections of `rigidifiedPicardFunctor _ _ _ ⋙ forget CommGrpCat`, which is separated by
    -- `h`, are by definition the rigidified classes
    refine (h.isSeparated _ (J.pullback_stable t' hc)).ext fun W g hg ↦ ?_
    have : IsEmpty W.left := not_nonempty_iff.mp (by simpa using hW W g hg)
    have : IsEmpty (pullback W.hom G.hom : Scheme.{u}) :=
      Function.isEmpty (pullback.fst W.hom G.hom)
    -- both sides are rigidified classes on the empty scheme `G_W`
    exact RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) W)
      (Subsingleton.elim _ _)

/-- **`Pic⁰` is an fpqc sheaf** when line bundles rigidified along the unit section have no
nontrivial automorphisms. -/
theorem isSheaf_rigidifiedPicardZeroFunctor_fpqc_of_hasTrivialRigidifiedAutomorphisms
    (h : HasTrivialRigidifiedAutomorphisms G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom)) :
    Presheaf.IsSheaf (Scheme.fpqcTopology.over S) (rigidifiedPicardZeroFunctor G) :=
  isSheaf_rigidifiedPicardZeroFunctor_of_isSheaf_rigidifiedPicardFunctor G
    (fun _ _ _ x ↦ h.of_isPullback (IsPullback.of_hasPullback x G.hom).flip _ _)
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
