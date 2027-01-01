/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
import TauCeti.AlgebraicGeometry.LineBundle.Pairing.FpqcDescent

/-!
# Fpqc descent of the triviality of the Mumford class

Let `G` be a monoid scheme over `S` such that line bundles rigidified along its unit section have no
nontrivial automorphisms, over any base change, and let `b : S' ⟶ S` be an fpqc cover. A line-bundle
class on `G` has trivial normalized Mumford class exactly when its pullback to the base change
`S' ×_S G` does. The Mumford class is trivial on the unit section of either factor of `G ×_S G`, so
that it is determined by its pullback to `(S' ×_S G) ×_S G`
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_of_pullback_whiskerRight_eq`).

Over a field, for a universally closed and geometrically integral `G` locally of finite type, the
same holds for every nonempty base change
(`TauCeti.GroupScheme.mumfordClass_mk_pullback_snd_eq_one_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- **Fpqc descent of the triviality of the Mumford class.** Let `G` be a monoid scheme over `S` for
which rigidified line bundles have no nontrivial automorphisms, and `b : S' ⟶ S` an fpqc cover. A
line-bundle class on `G` has trivial Mumford class exactly when its pullback to the base change
`S' ×_S G` does. -/
theorem mumfordClass_mk_pullback_snd_eq_one_iff_of_hasTrivialRigidifiedAutomorphisms
    (hRigid : HasTrivialRigidifiedAutomorphisms G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))
    {S' : Scheme.{u}} (b : S' ⟶ S) [IsFpqcCover b] {c : LineBundleClass G.left} :
    mumfordClass (Over.mk (pullback.fst b G.hom))
        (LineBundleClass.pullback (pullback.snd b G.hom) c) = 1 ↔ mumfordClass G c = 1 := by
  rw [← pullback_map_mumfordClass (H := Over.mk (pullback.fst b G.hom)) b (pullback.snd b G.hom)
    pullback.condition (baseChangeMonObj_one_left_snd b) (baseChangeMonObj_mul_left_snd b) c]
  refine ⟨fun hc ↦ ?_, fun hc ↦ by rw [hc, LineBundleClass.pullback_one]⟩
  -- view `S' ×_S G ⟶ G` as an fpqc cover `f` over `S`; its product with `G` over `S` is the square
  -- of `S' ×_S G` over `S'`
  let f : Over.mk (pullback.fst b G.hom ≫ b) ⟶ G :=
    Over.homMk (pullback.snd b G.hom) pullback.condition.symm
  have : IsFpqcCover f.left := inferInstanceAs (IsFpqcCover (pullback.snd b G.hom))
  let j := ((IsPullback.of_hasPullback (pullback.fst b G.hom) _).flip.paste_horiz
    (IsPullback.of_hasPullback b G.hom).flip).flip
  refine LineBundleClass.eq_of_pullback_whiskerRight_eq hRigid f ?_ ?_
  · have hj : j.isoPullback.hom ≫ (f ▷ G).left = pullback.map _ _ G.hom G.hom (pullback.snd b G.hom)
        (pullback.snd b G.hom) b pullback.condition pullback.condition := by
      apply pullback.hom_ext <;> simp [f, Over.whiskerRight_left]
    rw [LineBundleClass.pullback_one]
    refine (LineBundleClass.pullbackEquiv j.isoPullback).map_eq_one_iff.mp ?_
    rwa [LineBundleClass.pullbackEquiv_apply, LineBundleClass.pullback_comp, hj]
  · rw [LineBundleClass.pullback_one, Hom.one_def]
    exact pullback_lift_id_unit_mumfordClass G c

end TauCeti.GroupScheme
