/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Descent.Contraction.Section
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Rigidity under surjective base change

Let `π : X ⟶ S` have a section `x₀` and satisfy `𝒪_S ≅ π_*𝒪_X`. Two morphisms from `X` to a
group scheme over `S` that become equal after each base change in a jointly surjective family
differ by left translation by a section of the target. Evaluate the pointwise quotient at `x₀` to
recover that section. In particular, if the morphisms agree at `x₀`, they are equal over `S`.

Both statements rest on `CategoryTheory.Over.eq_toUnit_comp_of_factorsThrough`: a
morphism out of `X` whose map of points is constant on the fibres of `π` is pulled back from its
value at `x₀` (`TauCeti.AlgebraicGeometry.Descent.Contraction.Section`).

## References

* J. S. Milne, *Abelian Varieties*, 2022 revision, Proposition 20.1 (relative rigidity).
* N. M. Katz, *Serre–Tate local moduli*, Lemma 1.1.3 (infinitesimal rigidity).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Topology

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable {S : Scheme.{u}} {X G : Over S} [GrpObj G]

/-- If two morphisms into a group scheme agree after base change along each member of a jointly
surjective family, their pointwise quotient is pulled back from its value at any section of the
source, provided the structure map induces an isomorphism on the sections of the structure sheaves
over affine opens. -/
theorem div_eq_toUnit_comp_of_forall_pullback_map_eq {J : Type v} {T : J → Scheme.{u}}
    (i : ∀ j, T j ⟶ S) (hi : ⋃ j, Set.range (i j) = Set.univ)
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (x₀ : 𝟙_ (Over S) ⟶ X) {f g : X ⟶ G}
    (h : ∀ j, (Over.pullback (i j)).map f = (Over.pullback (i j)).map g) :
    f / g = toUnit X ≫ x₀ ≫ (f / g) := by
  have hpoints : ⇑(f / g).left = ⇑(1 : X ⟶ G).left := by
    funext x
    obtain ⟨j, t, ht⟩ := Set.mem_iUnion.mp (hi.symm ▸ Set.mem_univ (X.hom x))
    obtain ⟨z, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback x t ht.symm
    have hj := (Over.pullback_map_eq_map_iff_counit_comp_eq (i j) f g).mp (h j)
    have hquotient : (Over.mapPullbackAdj (i j)).counit.app X ≫ (f / g) =
        (Over.mapPullbackAdj (i j)).counit.app X ≫ (1 : X ⟶ G) := by
      simp only [GrpObj.comp_div, hj, div_self', comp_one]
    simpa only [Over.comp_left, Scheme.Hom.comp_apply, Over.mapPullbackAdj_counit_app,
      Over.homMk_left] using congrArg (fun k ↦ k.left z) hquotient
  refine Over.eq_toUnit_comp_of_factorsThrough hX x₀ (f / g) ?_
  rw [hpoints]
  intro a b hab
  simpa only [Hom.one_def, Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply] using
    congrArg (fun s ↦ η[G].left s) hab

/-- Two morphisms to a group scheme agree if they agree on a section and after base change along
each member of a jointly surjective family, provided the source has `𝒪_S ≅ π_*𝒪_X`. -/
theorem eq_of_forall_pullback_map_eq_of_isIso_app {J : Type v} {T : J → Scheme.{u}}
    (i : ∀ j, T j ⟶ S) (hi : ⋃ j, Set.range (i j) = Set.univ)
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    (x₀ : 𝟙_ (Over S) ⟶ X) {f g : X ⟶ G} (h₀ : x₀ ≫ f = x₀ ≫ g)
    (h : ∀ j, (Over.pullback (i j)).map f = (Over.pullback (i j)).map g) : f = g := by
  apply div_eq_one.mp
  rw [div_eq_toUnit_comp_of_forall_pullback_map_eq i hi hX x₀ h, GrpObj.comp_div, h₀, div_self',
    comp_one]

end AlgebraicGeometry.Scheme.Hom
