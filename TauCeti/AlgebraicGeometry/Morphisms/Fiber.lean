/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.CategoryTheory.Comma.Over

/-!
# Detecting properties of morphisms over a base on its fibres

For a morphism `f : X ⟶ Y` over `S`, the fibre over a point `y : Y` is a base change of
`fₛ : Xₛ ⟶ Yₛ`, where `s` is the image of `y` in `S`. This relates tests on the fibres over
`S` to tests on the fibres over `Y`. In particular, the maps `fₛ` detect surjectivity,
local quasi-finiteness and, for proper `f`, finiteness. For `f` locally of finite type they
detect formal unramifiedness, and for flat `f` locally of finite presentation they detect
étaleness. For finite flat `f`, they also determine its rank at every point of `Y`.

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
    unfold Scheme.Hom.fiberι Scheme.Hom.fiberToSpecResidueField
    exact IsPullback.of_hasPullback _ _
  have hbase : IsPullback (X.hom.fiberι (Y.hom y))
      ((Over.pullback (S.fromSpecResidueField (Y.hom y))).map f).left f.left
      (Y.hom.fiberι (Y.hom y)) := by
    unfold Scheme.Hom.fiberι
    exact (Over.isPullback_pullback_map_left (S.fromSpecResidueField (Y.hom y)) f).flip
  exact P.of_isPullback (houter.of_right' hbase) h

/-- A morphism over a scheme is surjective exactly when its maps on all fibres over the base
are surjective. -/
theorem surjective_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) :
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

/-- A morphism over a scheme is locally quasi-finite exactly when its maps on all fibres
over the base are locally quasi-finite. -/
theorem locallyQuasiFinite_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) :
    LocallyQuasiFinite f.left ↔
      ∀ s : S, LocallyQuasiFinite ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  exact fun h ↦ LocallyQuasiFinite.of_fiberToSpecResidueField f.left fun y ↦
    f.fiberToSpecResidueField_mem (P := @LocallyQuasiFinite) y (h (Y.hom y))

/-- A proper morphism over a scheme is finite exactly when its maps on all fibres over the
base are finite. -/
theorem isFinite_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) [IsProper f.left] :
    IsFinite f.left ↔
      ∀ s : S, IsFinite ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  intro h
  have : LocallyQuasiFinite f.left :=
    f.locallyQuasiFinite_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦ by
      have := h s
      infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite f.left

/-- The rank of a finite flat morphism over `S` agrees with a prescribed function on `S`
exactly when the map on each fibre over `S` has the prescribed rank there. -/
theorem finrank_left_eq_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y)
    [IsFinite f.left] [Flat f.left] (d : S → ℕ) :
    (∀ y : Y.left, f.left.finrank y = d (Y.hom y)) ↔
      ∀ (s : S) (y : Y.hom.fiber s),
        ((Over.pullback (S.fromSpecResidueField s)).map f).left.finrank y = d s := by
  -- The target of the base-changed map is the pullback defining `Y.hom.fiber s`.
  have hrank (s : S) (y : Y.hom.fiber s) :
      ((Over.pullback (S.fromSpecResidueField s)).map f).left.finrank y =
        f.left.finrank (Y.hom.fiberι s y) := by
    refine Scheme.Hom.finrank_of_isPullback (X.hom.fiberι s) _ f.left (Y.hom.fiberι s) ?_ y
    unfold Scheme.Hom.fiberι
    exact (Over.isPullback_pullback_map_left (S.fromSpecResidueField s) f).flip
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
theorem formallyUnramified_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y)
    [LocallyOfFiniteType f.left] :
    FormallyUnramified f.left ↔
      ∀ s : S, FormallyUnramified ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  exact fun h ↦ FormallyUnramified.of_formallyUnramified_fiberToSpecResidueField f.left fun y ↦
    f.fiberToSpecResidueField_mem (P := @FormallyUnramified) y (h (Y.hom y))

/-- A flat morphism over a scheme that is locally of finite presentation is étale exactly
when its maps on all fibres over the base are étale. -/
theorem etale_left_iff_forall_pullback_fromSpecResidueField (f : X ⟶ Y) [Flat f.left]
    [LocallyOfFinitePresentation f.left] :
    Etale f.left ↔ ∀ s : S, Etale ((Over.pullback (S.fromSpecResidueField s)).map f).left := by
  refine ⟨fun hf s ↦ MorphismProperty.overPullbackMap (S.fromSpecResidueField s) f hf, ?_⟩
  intro h
  have : FormallyUnramified f.left :=
    f.formallyUnramified_left_iff_forall_pullback_fromSpecResidueField.mpr fun s ↦
      (Etale.iff_flat_and_formallyUnramified.mp (h s)).2.1
  exact Etale.of_formallyUnramified_of_flat f.left

end CategoryTheory.Over.Hom
