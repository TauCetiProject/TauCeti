/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.CategoryTheory.Comma.Over

/-!
# Detecting properties of morphisms over a base on its fibres

For a morphism `f : X ⟶ Y` over `S`, the fibre over a point `y : Y` is a base change of
`fₛ : Xₛ ⟶ Yₛ`, where `s` is the image of `y` in `S`. This relates tests on the fibres over
`S` to tests on the fibres over `Y`. In particular, the maps `fₛ` detect surjectivity and,
for proper `f`, finiteness. For `f` locally of finite type they detect formal unramifiedness.
For finite flat `f`, they also determine its rank at every point of `Y`.

## References

* The Stacks Project, Tag 02LS (proper locally quasi-finite morphisms are finite).
* The Stacks Project, Tag 02G8 (unramifiedness and fibres).
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace CategoryTheory.Over.Hom

variable {S : Scheme.{u}} {X Y : Over S}

/-- The fibre of `f.left` over `y` inherits base-change-stable properties from the map on
fibres over the image of `y` in the base scheme. -/
theorem fiberToSpecResidueField_mem {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] (f : X ⟶ Y) (y : Y.left)
    (h : P ((Over.pullback (S.fromSpecResidueField (Y.hom y))).map f).left) :
    P (f.left.fiberToSpecResidueField y) := by
  -- The residue-field point of `y` factors through the base fibre of `Y`.
  have houter : IsPullback (f.left.fiberι y) (f.left.fiberToSpecResidueField y) f.left
      (Y.hom.asFiberHom y ≫ Y.hom.fiberι (Y.hom y)) := by
    rw [Scheme.Hom.asFiberHom_fiberι]
    exact IsPullback.of_hasPullback _ _
  exact P.of_isPullback (houter.of_right'
    (Over.isPullback_pullback_map_left (S.fromSpecResidueField (Y.hom y)) f).flip) h

/-- A morphism over a scheme is surjective exactly when its maps on all fibres over the base
are surjective. -/
theorem surjective_left_iff_forall_residueFiber (f : X ⟶ Y) :
    Surjective f.left ↔
      ∀ s : S, Surjective ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  intro h
  constructor
  intro y
  have hy := f.fiberToSpecResidueField_mem (P := @Surjective) y (h (Y.hom y))
  obtain ⟨x, -⟩ := hy.surj (IsLocalRing.closedPoint (Y.left.residueField y))
  have hx : f.left.fiberι y x ∈ Set.range (f.left.fiberι y) := ⟨x, rfl⟩
  rw [f.left.range_fiberι] at hx
  exact ⟨_, hx⟩

/-- A proper morphism over a scheme is finite exactly when its maps on all fibres over the
base are finite. -/
theorem isFinite_left_iff_forall_residueFiber (f : X ⟶ Y) [IsProper f.left] :
    IsFinite f.left ↔
      ∀ s : S, IsFinite ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  intro h
  have : LocallyQuasiFinite f.left := locallyQuasiFinite_iff_isFinite_fiber.mpr fun y ↦
    f.fiberToSpecResidueField_mem (P := @IsFinite) y (h (Y.hom y))
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

/-- The rank of a finite flat morphism over `S` agrees with a prescribed function on `S`
exactly when the map on each fibre over `S` has the prescribed rank there. -/
theorem finrank_left_eq_iff_forall_residueFiber (f : X ⟶ Y) [IsFinite f.left] [Flat f.left]
    (d : S → ℕ) :
    (∀ y : Y.left, f.left.finrank y = d (Y.hom y)) ↔
      ∀ (s : S) (y : Y.hom.fiber s),
        ((Over.pullback (S.fromSpecResidueField s)).map f).left.finrank y = d s := by
  have hrank (s : S) (y : Y.hom.fiber s) :
      ((Over.pullback (S.fromSpecResidueField s)).map f).left.finrank y =
        f.left.finrank (Y.hom.fiberι s y) :=
    Scheme.Hom.finrank_of_isPullback _ _ _ _
      (Over.isPullback_pullback_map_left (S.fromSpecResidueField s) f).flip y
  constructor
  · intro h s y
    have hy : Y.hom (Y.hom.fiberι s y) = s := by
      rw [← Scheme.Hom.comp_apply, Y.hom.fiber_fac, Scheme.Hom.comp_apply,
        Scheme.fromSpecResidueField_apply]
    rw [hrank, h, hy]
  · intro h y
    have hr := hrank (Y.hom y) (Y.hom.asFiber y)
    rw [Scheme.Hom.fiberι_asFiber] at hr
    exact hr.symm.trans (h _ _)

/-- A morphism over a scheme that is locally of finite type is formally unramified exactly when
its maps on all fibres over the base are formally unramified. -/
theorem formallyUnramified_left_iff_forall_residueFiber (f : X ⟶ Y)
    [LocallyOfFiniteType f.left] :
    FormallyUnramified f.left ↔
      ∀ s : S, FormallyUnramified ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  exact fun h ↦ FormallyUnramified.of_formallyUnramified_fiberToSpecResidueField f.left fun y ↦
    f.fiberToSpecResidueField_mem (P := @FormallyUnramified) y (h (Y.hom y))

end CategoryTheory.Over.Hom
