/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Example: the base-change square for the affine line over a finite field extension

Let `k'` be a finite extension of degree `d = [k' : k]` of a field `k`. Base change of the affine
line `f : 𝔸¹_k = Spec k[X] ⟶ Spec k` along `g : Spec k' ⟶ Spec k` gives the cartesian square

```text
𝔸¹_{k'} --g'--> 𝔸¹_k
   |f'            |f
Spec k' --g---> Spec k
```

(`TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial`), with `f` flat of relative dimension
one and `g` finite. This file computes both sides of the base-change formula
`f^* g_* = g'_* f'^*` of `TauCeti.AlgebraicGeometry.Chow.cyclesMap_cyclesPullback_of_isPullback` and
`TauCeti.AlgebraicGeometry.Chow.ChowGroup.flatPullback_properPushforward` on the zero-cycle `[pt]`
of the point of `Spec k'`, without using that formula. Both are `d [𝔸¹_k]`, where `[𝔸¹_k]` is the
cycle of the generic point of `𝔸¹_k`:

* `g_* [pt] = d [pt]`, since the residue degree of `g` is `[k' : k]`, and the pullback of the point
  cycle to the integral scheme `𝔸¹_k` is its fundamental cycle, so `f^* g_* [pt] = d [𝔸¹_k]`
  (`FlatPullbackBaseChangeExample.coe_cyclesPullback_cyclesMap_pointCycle`);
* `f'^* [pt] = [𝔸¹_{k'}]`, and `g'` is finite flat of rank `d`, so its residue degree at the
  generic point, the degree `[k'(X) : k(X)]` of the function fields, is `d` and
  `g'_* f'^* [pt] = d [𝔸¹_k]`
  (`FlatPullbackBaseChangeExample.coe_cyclesMap_cyclesPullback_pointCycle`).

See Fulton, *Intersection Theory*, Proposition 1.7, and
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Polynomial

universe u

namespace TauCeti.AlgebraicGeometry.Chow.FlatPullbackBaseChangeExample

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k']

/-- The structure morphism `𝔸¹_k = Spec k[X] ⟶ Spec k` of the affine line over a field `k`. -/
noncomputable abbrev line : Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[X]))

/-- The morphism `Spec k' ⟶ Spec k` of a field extension `k'` of `k`. -/
noncomputable abbrev extension : Spec (.of k') ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k'))

/-- The morphism `𝔸¹_{k'} ⟶ 𝔸¹_k` extending the coefficients of polynomials from `k` to `k'`. -/
noncomputable abbrev lineExtension : Spec (.of k'[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap k k')))

/-! All four schemes are `k`-schemes through Mathlib's `specOverSpec`, and so are the four
morphisms of the square. -/

local instance isOver_line : (line k).IsOver (Spec (.of k)) :=
  ⟨by rw [specOverSpec_over, specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id,
    Spec.map_id, Category.comp_id]⟩

local instance isOver_line_extension : (line k').IsOver (Spec (.of k)) :=
  ⟨by rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]⟩

local instance isOver_extension : (extension k k').IsOver (Spec (.of k)) :=
  ⟨by rw [specOverSpec_over, specOverSpec_over, Algebra.algebraMap_self, CommRingCat.ofHom_id,
    Spec.map_id, Category.comp_id]⟩

local instance isOver_lineExtension : (lineExtension k k').IsOver (Spec (.of k)) :=
  ⟨by
    rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    simp⟩

local instance surjective_extension : Surjective (extension k k') :=
  ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k', Subsingleton.elim _ _⟩⟩

local instance surjective_lineExtension : Surjective (lineExtension k k') :=
  MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial k k').flip inferInstance

local instance flat_lineExtension : Flat (lineExtension k k') :=
  MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial k k').flip inferInstance

/-- The unique point of the spectrum of a field `K`: `IsLocalRing.closedPoint K`, read as a point
of the scheme `Spec K`. -/
noncomputable abbrev point (K : Type u) [Field K] : Spec (.of K) :=
  IsLocalRing.closedPoint K

open scoped Classical in
/-- The zero-cycle `[pt]` of the point of the spectrum of a field `K`. -/
noncomputable abbrev pointCycle (K : Type u) [Field K] : cyclesOfDimension (Spec (.of K)) 0 :=
  ⟨Function.locallyFinsuppWithin.single (point K) 1,
    single_mem_cyclesOfDimension_zero (IsLocalRing.isClosed_singleton_closedPoint K) 1⟩

open scoped Classical in
/-- The underlying cycle of `pointCycle K` is `[pt]`. -/
lemma coe_pointCycle (K : Type u) [Field K] :
    (pointCycle K : AlgebraicCycle (Spec (.of K)) ℤ) =
      Function.locallyFinsuppWithin.single (point K) 1 :=
  rfl

variable [FiniteDimensional k k']

local instance isFinite_extension : IsFinite (extension k k') := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

local instance isFinite_lineExtension : IsFinite (lineExtension k k') :=
  MorphismProperty.of_isPullback (isPullback_SpecMap_polynomial k k').flip inferInstance

/-- The residue degree of `𝔸¹_{k'} ⟶ 𝔸¹_k` at the generic point is `[k' : k]`: it is the degree
`[k'(X) : k(X)]` of the function fields, which is the rank of the finite flat morphism
`𝔸¹_{k'} ⟶ 𝔸¹_k`, the base change of `Spec k' ⟶ Spec k`. -/
private lemma residueDegree_lineExtension_genericPoint :
    (lineExtension k k').residueDegree (genericPoint (Spec (.of k'[X]))) =
      Module.finrank k k' := by
  rw [← Scheme.Hom.finrank_fieldRange_functionFieldMap_eq_residueDegree,
    ← Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap _ (genericPoint _),
    Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_SpecMap_polynomial k k').flip]
  exact (Scheme.Hom.finrank_SpecMap_algebraMap k k' _).trans
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := k) (M := k')) _)

open scoped Classical in
/-- **One side of the base-change square**: `f^* g_* [pt] = [k' : k] [𝔸¹_k]`, for the affine line
`f : 𝔸¹_k ⟶ Spec k` and `g : Spec k' ⟶ Spec k` of a finite extension. -/
theorem coe_cyclesPullback_cyclesMap_pointCycle :
    (cyclesPullback k (line k) 1 (cyclesMap k (extension k k') (pointCycle k')) :
      AlgebraicCycle (Spec (.of k[X])) ℤ) =
      Function.locallyFinsuppWithin.single (genericPoint (Spec (.of k[X])))
        (Module.finrank k k' : ℤ) := by
  rw [coe_cyclesPullback, coe_cyclesMap, coe_pointCycle, AlgebraicCycle.map_height_single k,
    Scheme.Hom.residueDegree_SpecMap_algebraMap, one_mul,
    AlgebraicCycle.pullback_single_of_isIntegral]

open scoped Classical in
/-- **The other side of the base-change square**: `g'_* f'^* [pt] = [k' : k] [𝔸¹_k]`, for the base
changes `f' : 𝔸¹_{k'} ⟶ Spec k'` and `g' : 𝔸¹_{k'} ⟶ 𝔸¹_k` of the affine line
`f : 𝔸¹_k ⟶ Spec k` and of `g : Spec k' ⟶ Spec k`. -/
theorem coe_cyclesMap_cyclesPullback_pointCycle :
    (cyclesMap k (lineExtension k k') (cyclesPullback k (line k') 1 (pointCycle k')) :
      AlgebraicCycle (Spec (.of k[X])) ℤ) =
      Function.locallyFinsuppWithin.single (genericPoint (Spec (.of k[X])))
        (Module.finrank k k' : ℤ) := by
  rw [coe_cyclesMap, coe_cyclesPullback, coe_pointCycle,
    AlgebraicCycle.pullback_single_of_isIntegral, AlgebraicCycle.map_height_single k,
    residueDegree_lineExtension_genericPoint, one_mul, Scheme.Hom.genericPoint_eq_of_isDominant]

end TauCeti.AlgebraicGeometry.Chow.FlatPullbackBaseChangeExample
