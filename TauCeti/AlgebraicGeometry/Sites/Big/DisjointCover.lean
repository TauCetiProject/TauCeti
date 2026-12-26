/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Sections on a disjoint union in a big site

Let `J` be a topology on schemes finer than the Zariski topology, such as the étale, fppf or fpqc
topology, and `S` a scheme. For every sheaf on the big site `J.over S`, restriction to the members
of a disjoint union of `S`-schemes exhibits its sections on the union as the product of its
sections on the members (`AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`): the members form
a Zariski cover of the union, and the overlaps of distinct members are empty, so the
compatibility conditions impose no relations. This follows the small étale case
`AlgebraicGeometry.Scheme.Etale.isLimitSectionsDisjointCover`.

## Main declarations

* `AlgebraicGeometry.Scheme.sigmaOver`: the disjoint union of a family of `S`-schemes.
* `AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`: the sections of a sheaf on `J.over S` over
  a disjoint union of `S`-schemes are the product of its sections over the members.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}} {ι : Type*} [Small.{u} ι] (V : ι → Over S)

/-- The disjoint union, over `S`, of a family of `S`-schemes: the coproduct `∐ (V i).left` of the
underlying schemes, with the structure morphism induced by those of the `V i`. -/
abbrev sigmaOver : Over S :=
  Over.mk (Sigma.desc fun i ↦ (V i).hom)

/-- The inclusion of a member of a family of `S`-schemes into its disjoint union. -/
abbrev sigmaOverι (i : ι) : V i ⟶ sigmaOver V :=
  Over.homMk (Sigma.ι (fun i ↦ (V i).left) i)

/-- **Sections on a disjoint union.** For a topology `J` on schemes finer than the Zariski
topology, restriction to the members of a disjoint union of `S`-schemes exhibits the sections of a
sheaf on `J.over S` as a product. -/
def isLimitSectionsSigmaOver {J : GrothendieckTopology Scheme.{u}} (hZ : zariskiTopology ≤ J)
    {A : Type*} [Category* A] (G : Sheaf (J.over S) A) :
    IsLimit (Fan.mk (G.obj.obj (op (sigmaOver V))) fun i ↦ G.obj.map (sigmaOverι V i).op) := by
  have hf : Sieve.ofArrows V (sigmaOverι V) ∈ (J.over S) (sigmaOver V) := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact hZ _ (sigmaOpenCover fun i ↦ (V i).left).mem_grothendieckTopology
  have compat {B : A} (s : ∀ i, B ⟶ G.obj.obj (op (V i))) {W : Over S} {i j : ι}
      (a : W ⟶ V i) (b : W ⟶ V j) (e : a ≫ sigmaOverι V i = b ≫ sigmaOverι V j) :
      s i ≫ G.obj.map a.op = s j ≫ G.obj.map b.op := by
    have e' : a.left ≫ Sigma.ι (fun i ↦ (V i).left) i = b.left ≫ Sigma.ι (fun i ↦ (V i).left) j :=
      by simpa only [Over.comp_left, Over.homMk_left] using congrArg CommaMorphism.left e
    by_cases hij : i = j
    · subst j
      rw [Over.OverMorphism.ext ((cancel_mono _).mp e')]
    · have : IsEmpty W.left := isEmpty_of_commSq_sigmaι_of_ne ⟨e'⟩ hij
      refine (G.isTerminalOfBotCover W ?_).hom_ext _ _
      rw [GrothendieckTopology.mem_over_iff, OrderIso.map_bot]
      exact hZ _ (bot_mem_grothendieckTopology _)
  refine Fan.IsLimit.mk _
    (fun s ↦ G.property.amalgamateOfArrows _ hf s.proj fun {_ _ _} a b e ↦ compat s.proj a b e)
    (fun s i ↦ G.property.amalgamateOfArrows_map _ hf s.proj _ i) (fun s m hm ↦ ?_)
  exact G.property.hom_ext_ofArrows _ hf fun i ↦
    (hm i).trans (G.property.amalgamateOfArrows_map _ hf s.proj _ i).symm

end AlgebraicGeometry.Scheme
