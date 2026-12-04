/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Hom

/-!
# Tests of pullbacks along the identity and along composites

The fibres of the pullback `id*V` of a vector bundle `V → Y` along the identity are those of `V`,
and for smooth maps `f : X → Y` and `g : Y → Z` the fibres of the iterated pullback `f*(g*V')` are
those of the pullback `(g ∘ f)*V'` along the composite. These identifications are smooth maps of
total spaces (`Bundle.Pullback.contMDiff_totalSpaceMk_id`,
`Bundle.Pullback.contMDiff_totalSpaceMk_comp`), so they identify the tests, the compactly
supported smooth sections, as continuous linear maps of the test spaces.

## Main declarations

* `TauCeti.BundleTest.Pullback.idTestCLM`: the tests of `V` as tests of `id*V`.
* `TauCeti.BundleTest.Pullback.compTestCLM`: the tests of `(g ∘ f)*V'` as tests of `f*(g*V')`.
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

/-- The linear map underlying `TauCeti.BundleTest.Pullback.idTestCLM`. -/
private def idTestLinearMap :
    BundleTest J F V →ₗ[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) :=
  (ofCompactlySupported J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    ).toLinearMap ∘ₗ
  ContMDiffSection.mapCompactlySupported (V := V)
    (W := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    (fun _ ↦ LinearMap.id) Bundle.Pullback.contMDiff_totalSpaceMk_id ∘ₗ
  (ofCompactlySupported J F V).symm.toLinearMap

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [ContMDiffVectorBundle ∞ F V J] in
private theorem idTestLinearMap_apply (s : BundleTest J F V) (y : Y) :
    idTestLinearMap s y = s y := by
  simp only [idTestLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  -- The fibre maps are identities between fibres which are equal by definition, so the goal is
  -- not type-correct at the transparency `rw` uses; the equations are composed as terms instead.
  exact (DFunLike.congr_fun (ContMDiffSection.coe_mapCompactlySupported _ _ _) _).trans
    (ContMDiffSection.mapLinearMap_apply _ _ _ _)

/-- The **tests of `V` as tests of its pullback `id*V` along the identity**: the fibre `(id*V) y`
is `V y`, and a test `s` of `V` is the test `y ↦ s y` of `id*V`. -/
def idTestCLM :
    BundleTest J F V →L[ℝ]
      BundleTest J F ((ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V) where
  toLinearMap := idTestLinearMap
  cont := continuous_of_apply_eq_pullback (V := V)
    (V' := (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮J, Y; J, Y⟯)) *ᵖ V)
    ContMDiffMap.id (fun _ v ↦ v) contMDiff_id _ idTestLinearMap_apply fun K ↦
      ⟨K, fun s hs ↦ by
        refine (closure_mono fun y hy ↦ ?_).trans hs
        exact mt (fun h ↦ (idTestLinearMap_apply s y).trans h) hy⟩

-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass id *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The test `idTestCLM s` of `id*V` has the values of the test `s` of `V`. -/
theorem idTestCLM_apply (s : BundleTest J F V) (y : Y) : idTestCLM s y = s y :=
  idTestLinearMap_apply s y

/-- The linear map underlying `TauCeti.BundleTest.Pullback.compTestCLM`. -/
private def compTestLinearMap (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') →ₗ[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) :=
  (ofCompactlySupported I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    ).toLinearMap ∘ₗ
  ContMDiffSection.mapCompactlySupported (V := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
    (W := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    (fun _ ↦ LinearMap.id) (Bundle.Pullback.contMDiff_totalSpaceMk_comp g f) ∘ₗ
  (ofCompactlySupported I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')).symm.toLinearMap

omit [LocallyCompactSpace E] [IsManifold I ∞ X] [LocallyCompactSpace E'] [IsManifold J ∞ Y]
  [LocallyCompactSpace E''] [IsManifold K ∞ Z] [ContMDiffVectorBundle ∞ F V' K] in
private theorem compTestLinearMap_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) (x : X) :
    compTestLinearMap g f s x = s x := by
  simp only [compTestLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearEquiv.symm_apply_apply]
  -- The fibre maps are identities between fibres which are equal by definition, so the goal is
  -- not type-correct at the transparency `rw` uses; the equations are composed as terms instead.
  exact (DFunLike.congr_fun (ContMDiffSection.coe_mapCompactlySupported _ _ _) _).trans
    (ContMDiffSection.mapLinearMap_apply _ _ _ _)

/-- The **tests of `(g ∘ f)*V'` as tests of the iterated pullback `f*(g*V')`**, for smooth maps
`f : X → Y` and `g : Y → Z`: both fibres over `x` are `V' (g (f x))`, and a test `s` of
`(g ∘ f)*V'` is the test `x ↦ s x` of `f*(g*V')`. -/
def compTestCLM (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯) :
    BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V') →L[ℝ]
      BundleTest I F ((ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V')) where
  toLinearMap := compTestLinearMap g f
  cont := continuous_of_apply_eq_pullback (V := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
    (V' := (ContinuousMap.ofClass f) *ᵖ ((ContinuousMap.ofClass g) *ᵖ V'))
    ContMDiffMap.id (fun _ v ↦ v)
    ((Bundle.Pullback.contMDiff_totalSpaceMk_comp g f).comp (Bundle.Pullback.contMDiff_lift
      (E := (ContinuousMap.ofClass (g.comp f)) *ᵖ V')
      (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮I, X; I, X⟯)) contMDiff_id))
    _ (compTestLinearMap_apply g f) fun K ↦
      ⟨K, fun s hs ↦ by
        refine (closure_mono fun x hx ↦ ?_).trans hs
        exact mt (fun h ↦ (compTestLinearMap_apply g f s x).trans h) hx⟩

omit [LocallyCompactSpace E'] [IsManifold J ∞ Y] [LocallyCompactSpace E''] [IsManifold K ∞ Z] in
-- Not `@[simp]`, for the same reason as `TauCeti.BundleTest.Pullback.idTestCLM_apply`.
/-- The test `compTestCLM g f s` of `f*(g*V')` has the values of the test `s` of `(g ∘ f)*V'`. -/
theorem compTestCLM_apply (g : C^∞⟮J, Y; K, Z⟯) (f : C^∞⟮I, X; J, Y⟯)
    (s : BundleTest I F ((ContinuousMap.ofClass (g.comp f)) *ᵖ V')) (x : X) :
    compTestCLM g f s x = s x :=
  compTestLinearMap_apply g f s x

end TauCeti.BundleTest.Pullback
