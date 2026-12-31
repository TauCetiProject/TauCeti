/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.InvariantAction
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
public import TauCeti.CategoryTheory.Sites.Over.Basic

/-!
# Torsors over the target of an invariant morphism

Let `J` be a Grothendieck topology on a category `C` with pullbacks, let a group object `G` of
`Over S` act on `Y`, and let `q : Y ⟶ X` be an invariant morphism over `S`. Then `Y` is a torsor
over `X` for `J`, under the base change of `G` to `X`, if and only if the kernel pair of `q` is
`G ⊗ Y` and `q` generates a covering sieve
(`CategoryTheory.GrothendieckTopology.isTorsor_modObjMkLeft_iff`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

attribute [local instance] Over.cartesianMonoidalCategory

namespace CategoryTheory.GrothendieckTopology

variable {C : Type*} [Category* C] [HasPullbacks C] (J : GrothendieckTopology C) {S : C}
  {G : Grp (Over S)} {X Y : Over S} [ModObj G.X Y]

/-- For an invariant morphism `q : Y ⟶ X`, the object `Y` over `X` is a torsor under the base
change of `G` to `X` if and only if the kernel pair of `q` is `G ⊗ Y`, with projections
`(g, y) ↦ g • y` and `(g, y) ↦ y`, and `q` generates a covering sieve of `X`. -/
theorem isTorsor_modObjMkLeft_iff (q : Y ⟶ X) (hq : γ[G.X,Y] ≫ q = snd G.X Y ≫ q) :
    letI : ModObj ((Over.pullback X.hom).mapGrp.obj G).X (Over.mk q.left) :=
      Over.modObjMkLeft q hq
    (J.over X.left).IsTorsor ((Over.pullback X.hom).mapGrp.obj G) (Over.mk q.left) ↔
      IsPullback γ[G.X,Y] (snd G.X Y) q q ∧
        Sieve.generate (Presieve.singleton q.left) ∈ J X.left := by
  let : ModObj ((Over.pullback X.hom).mapGrp.obj G).X (Over.mk q.left) :=
    Over.modObjMkLeft q hq
  rw [← Over.isIso_leftSMul_modObjMkLeft_iff q hq]
  exact ⟨fun h ↦ ⟨h.isIso_leftSMul, (J.coversTop_over_iff _).1 h.coversTop⟩,
    fun h ↦ ⟨h.1, (J.coversTop_over_iff _).2 h.2⟩⟩

end CategoryTheory.GrothendieckTopology
