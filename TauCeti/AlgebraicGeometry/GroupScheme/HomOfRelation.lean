/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import TauCeti.CategoryTheory.Sites.HomOfRelation

/-!
# Homomorphisms of group schemes from relations total on an fpqc cover

Let `A`, `B`, `W` be group objects over a scheme `S` and `f : W ⟶ B` a homomorphism. A
relation `R` between the points of `W` and of `A`, stable under pull-back and quotients, whose only
points related to `1` are killed by `f`, defines a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f`
whenever `R x y`, as soon as every member of an fpqc cover of `A` is related to some point of `W`
(`TauCeti.GroupScheme.exists_isMonHom_of_rel`). This is the case of the fpqc topology of
`CategoryTheory.GrothendieckTopology.exists_isMonHom_of_rel`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Geometry/PointsOfProperSchemes.lean` (`New.Variety.exists_hom_of_rel`), with
multiplicative group objects in place of additive ones.
-/

public section

open CategoryTheory GrothendieckTopology CartesianMonoidalCategory MonObj

open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} {A B W : Over S} [GrpObj A] [GrpObj B] [GrpObj W]

/-- **Homomorphisms from a relation total on an fpqc cover.** Let `f : W ⟶ B` be a homomorphism of
group objects over `S`, and `R` a relation between the points of `W`
and of `A` with values in the same `S`-scheme, stable under pull-back and under quotients, such that
`x ≫ f = 1` whenever `x` is related to `1`. If every member of an fpqc cover of `A` is related to
some point of `W`, then there is a homomorphism `F : A ⟶ B` with `y ≫ F = x ≫ f` whenever `x` is
related to `y`. -/
theorem exists_isMonHom_of_rel (f : W ⟶ B) [IsMonHom f]
    (R : ∀ {T : Over S}, (T ⟶ W) → (T ⟶ A) → Prop)
    (h_nat : ∀ {T' T : Over S} {x : T ⟶ W} {y : T ⟶ A} (a : T' ⟶ T),
      R x y → R (a ≫ x) (a ≫ y))
    (h_div : ∀ {T : Over S} {x x' : T ⟶ W} {y y' : T ⟶ A},
      R x y → R x' y' → R (x / x') (y / y'))
    (h_ker : ∀ {T : Over S} (x : T ⟶ W), R x 1 → x ≫ f = 1) (P : Presieve A.left)
    (hP : P ∈ AlgebraicGeometry.Scheme.fpqcPrecoverage A.left)
    (h_total : ∀ (Z : AlgebraicGeometry.Scheme.{u}) (g : Z ⟶ A.left),
      P g → ∃ x : Over.mk (g ≫ A.hom) ⟶ W, R x (Over.homMk g)) :
    ∃ F : A ⟶ B, IsMonHom F ∧
      ∀ (T : Over S) (x : T ⟶ W) (y : T ⟶ A), R x y → y ≫ F = x ≫ f := by
  -- The points of `A` related to some point of `W` form a sieve, which contains the fpqc cover.
  let D : Sieve A :=
    { arrows _ y := ∃ x, R x y, downward_closed := fun ⟨x, hx⟩ a ↦ ⟨a ≫ x, h_nat a hx⟩ }
  have hD : Sieve.overEquiv A D ∈ AlgebraicGeometry.Scheme.fpqcTopology A.left :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.2
      ⟨P, hP, fun Z g hg ↦ (Sieve.overEquiv_iff D g).2 (h_total Z g hg)⟩
  exact GrothendieckTopology.exists_isMonHom_of_rel f R h_nat h_div h_ker
    ((AlgebraicGeometry.Scheme.fpqcTopology.mem_over_iff D).2 hD) fun _ _ hy ↦ hy

end TauCeti.GroupScheme
