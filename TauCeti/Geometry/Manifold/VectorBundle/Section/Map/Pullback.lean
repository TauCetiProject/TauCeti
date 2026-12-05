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
sections, as continuous linear maps of the test spaces which keep supports.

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

section Transport

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W₁ : X → Type*} [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)] [∀ x, TopologicalSpace (W₁ x)]
  [TopologicalSpace (TotalSpace F W₁)] [FiberBundle F W₁] [VectorBundle ℝ F W₁]
  [ContMDiffVectorBundle ∞ F W₁ I]
  {W₂ : X → Type*} [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)] [∀ x, TopologicalSpace (W₂ x)]
  [TopologicalSpace (TotalSpace G W₂)] [FiberBundle G W₂] [VectorBundle ℝ G W₂]
  [ContMDiffVectorBundle ∞ G W₂ I]
  (φ : ∀ x, W₁ x →ₗ[ℝ] W₂ x)
  (hφ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F W₁ ↦ (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace G W₂)))

/-- The linear map underlying `TauCeti.BundleTest.Pullback.mapTestCLM`. -/
private def mapTestLinearMap : BundleTest I F W₁ →ₗ[ℝ] BundleTest I G W₂ :=
  (ofCompactlySupported I G W₂).toLinearMap ∘ₗ ContMDiffSection.mapCompactlySupported φ hφ ∘ₗ
    (ofCompactlySupported I F W₁).symm.toLinearMap

omit [LocallyCompactSpace E] [IsManifold I ∞ X] [ContMDiffVectorBundle ∞ F W₁ I]
  [ContMDiffVectorBundle ∞ G W₂ I] in
private theorem mapTestLinearMap_apply (s : BundleTest I F W₁) (x : X) :
    mapTestLinearMap φ hφ s x = φ x (s x) := by
  simp only [mapTestLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun (ContMDiffSection.coe_mapCompactlySupported _ _ _) _).trans
    (ContMDiffSection.mapLinearMap_apply _ _ _ _)

/-- The tests of `W₁` sent to tests of `W₂` by smooth fibrewise linear maps `φ x : W₁ x → W₂ x`.
Both identifications of this file are the case of identity fibre maps between fibres which are
equal by definition. -/
private def mapTestCLM : BundleTest I F W₁ →L[ℝ] BundleTest I G W₂ where
  toLinearMap := mapTestLinearMap φ hφ
  -- The pullback `id*W₁` along the identity has the fibres of `W₁` by definition, so `φ` is also
  -- a smooth map out of it, and `s (ContMDiffMap.id x)` is `s x` by definition.
  cont := continuous_of_apply_eq_pullback ContMDiffMap.id (fun x v ↦ φ x v)
    (hφ.comp (Bundle.Pullback.contMDiff_lift (F := F) (E := W₁)
      (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮I, X; I, X⟯)) contMDiff_id))
    _ (mapTestLinearMap_apply φ hφ) fun K ↦ ⟨K, fun s hs ↦ (closure_mono fun x ↦
      mt fun h ↦ (mapTestLinearMap_apply φ hφ s x).trans (by rw [h, map_zero])).trans hs⟩

private theorem mapTestCLM_apply (s : BundleTest I F W₁) (x : X) :
    mapTestCLM φ hφ s x = φ x (s x) :=
  mapTestLinearMap_apply φ hφ s x

private theorem support_mapTestCLM (hinj : ∀ x, Function.Injective (φ x)) (s : BundleTest I F W₁) :
    {x | mapTestCLM φ hφ s x ≠ 0} = {x | s x ≠ 0} :=
  Set.ext fun x ↦ by
    simp only [Set.mem_ofPred_eq, mapTestCLM_apply, map_ne_zero_iff _ (hinj x)]

end Transport

/-- The **tests of `V` as tests of its pullback `id*V` along the identity**: the fibre `(id*V) y`
is `V y`, and a test `s` of `V` is the test `y ↦ s y` of `id*V`. -/
def idTestCLM :
    BundleTest J F V →L[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) :=
  mapTestCLM (W₂ := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    (fun _ ↦ LinearMap.id)
    ((Bundle.Pullback.idDiffeomorph (m := ∞) (n := ∞) (I := J) (F := F) V).symm.contMDiff.congr
      fun p ↦ (Bundle.Pullback.idDiffeomorph_symm_apply (m := ∞) (n := ∞) (E := V) p).symm)

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass id *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The test `idTestCLM s` of `id*V` has the values of the test `s` of `V`. -/
theorem idTestCLM_apply (s : BundleTest J F V) (y : Y) : idTestCLM s y = s y :=
  -- `LinearMap.id (s y)` is `s y` by definition.
  mapTestCLM_apply _ _ s y

-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The identification `idTestCLM` keeps supports: `idTestCLM s` vanishes exactly where `s` does. -/
theorem support_idTestCLM (s : BundleTest J F V) : {y | idTestCLM s y ≠ 0} = {y | s y ≠ 0} :=
  support_mapTestCLM _ _ (fun _ ↦ Function.injective_id) s

/-- The **tests of `(g ∘ f)*V'` as tests of the iterated pullback `f*(g*V')`**, for smooth maps
`f : X → Y` and `g : Y → Z`: both fibres over `x` are `V' (g (f x))`, and a test `s` of
`(g ∘ f)*V'` is the test `x ↦ s x` of `f*(g*V')`. -/
def compTestCLM (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') →L[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) :=
  mapTestCLM (W₁ := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
    (W₂ := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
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
  mapTestCLM_apply _ _ s x

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The identification `compTestCLM g f` keeps supports: `compTestCLM g f s` vanishes exactly
where `s` does. -/
theorem support_compTestCLM (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) :
    {x | compTestCLM g f s x ≠ 0} = {x | s x ≠ 0} :=
  support_mapTestCLM _ _ (fun _ ↦ Function.injective_id) s

end TauCeti.BundleTest.Pullback
