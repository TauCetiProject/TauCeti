/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# Tests of pullbacks along the identity and along composites

The fibres of the pullback `id*V` of a vector bundle `V → Y` along the identity are those of `V`,
and for smooth maps `f : X → Y` and `g : Y → Z` the fibres of the iterated pullback `f*(g*V')` are
those of the pullback `(g ∘ f)*V'` along the composite. These identifications are smooth maps of
total spaces, the diffeomorphisms `Bundle.Pullback.idDiffeomorph` and
`Bundle.Pullback.compDiffeomorph`, so they identify the tests, the compactly supported smooth
sections, as continuous linear maps of the test spaces which keep supports: both are the action
`TauCeti.BundleTest.mapCLM` of identity fibre maps between fibres which are equal by definition.

## Main declarations

* `TauCeti.BundleTest.Pullback.idTestCLM`: the tests of `V` as tests of `id*V`.
* `TauCeti.BundleTest.Pullback.compTestCLM`: the tests of `(g ∘ f)*V'` as tests of `f*(g*V')`.
* `TauCeti.BundleTest.Pullback.support_idTestCLM`,
  `TauCeti.BundleTest.Pullback.support_compTestCLM`: both identifications keep supports.
-/

public noncomputable section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.BundleTest.Pullback

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [ContMDiffVectorBundle ∞ F V J]

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [LocallyCompactSpace E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]
  {V' : Z → Type*} [∀ z, AddCommGroup (V' z)] [∀ z, Module ℝ (V' z)] [∀ z, TopologicalSpace (V' z)]
  [TopologicalSpace (TotalSpace F V')] [FiberBundle F V'] [VectorBundle ℝ F V']
  [ContMDiffVectorBundle ∞ F V' K]

/-- The **tests of `V` as tests of its pullback `id*V` along the identity**: the fibre `(id*V) y`
is `V y`, and a test `s` of `V` is the test `y ↦ s y` of `id*V`. -/
def idTestCLM :
    BundleTest J F V →L[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) :=
  mapCLM (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    (fun _ ↦ LinearMap.id)
    ((Bundle.Pullback.idDiffeomorph (m := ∞) (n := ∞) (I := J) (F := F) V).symm.contMDiff.congr
      fun p ↦ (Bundle.Pullback.idDiffeomorph_symm_apply (m := ∞) (n := ∞) (E := V) p).symm)

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass id *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The test `idTestCLM s` of `id*V` has the values of the test `s` of `V`. -/
theorem idTestCLM_apply (s : BundleTest J F V) (y : Y) : idTestCLM s y = s y :=
  -- `LinearMap.id (s y)` is `s y` by definition.
  mapCLM_apply _ _ s y

-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The identification `idTestCLM` keeps supports: `idTestCLM s` vanishes exactly where `s` does. -/
theorem support_idTestCLM (s : BundleTest J F V) : {y | idTestCLM s y ≠ 0} = {y | s y ≠ 0} :=
  support_mapCLM _ _ (fun _ ↦ Function.injective_id) s

/-- The **tests of `(g ∘ f)*V'` as tests of the iterated pullback `f*(g*V')`**, for smooth maps
`f : X → Y` and `g : Y → Z`: both fibres over `x` are `V' (g (f x))`, and a test `s` of
`(g ∘ f)*V'` is the test `x ↦ s x` of `f*(g*V')`. -/
def compTestCLM (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') →L[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) :=
  mapCLM (V := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
    (W := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    (fun _ ↦ LinearMap.id)
    (by
      -- `compDiffeomorph` is stated for the pullbacks along the coercions of `g`, `f` and `g ∘ f`,
      -- equal by definition to those along `ContinuousMap.ofClass`; `exact` checks this against
      -- the expected type.
      exact (Bundle.Pullback.compDiffeomorph (n := ∞) (F := F) V' g f).contMDiff.congr
        fun p ↦ (Bundle.Pullback.compDiffeomorph_apply (n := ∞) g f p).symm)

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The test `compTestCLM g f s` of `f*(g*V')` has the values of the test `s` of `(g ∘ f)*V'`. -/
theorem compTestCLM_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) (x : X) :
    compTestCLM g f s x = s x :=
  -- `LinearMap.id (s x)` is `s x` by definition.
  mapCLM_apply _ _ s x

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The identification `compTestCLM g f` keeps supports: `compTestCLM g f s` vanishes exactly
where `s` does. -/
theorem support_compTestCLM (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) :
    {x | compTestCLM g f s x ≠ 0} = {x | s x ≠ 0} :=
  support_mapCLM _ _ (fun _ ↦ Function.injective_id) s

end TauCeti.BundleTest.Pullback
