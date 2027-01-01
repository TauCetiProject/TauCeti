/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.ConstSMul

/-!
# Continuous transport of compactly supported sections and native bundle tests

A smooth fibrewise linear equivalence whose expressions in common frame domains are smooth families
of continuous linear maps in both directions is continuous on every fixed-support stage
(`ContMDiffSection.mapSupportedInCLE`). It therefore transports the final locally convex
compact-support topologies (`ContMDiffSection.mapCompactlySupportedCLE`) and native smooth bundle
tests (`TauCeti.BundleTest.mapCLE`). The frames and domains are arbitrary. Only the comparison
with native bundle tests needs a covering family and a locally compact base model. No
completeness or finite-dimensionality of the fibre models is required.

More generally, let `g : X → M` be a smooth map and `ϕ x : V (g x) → V' x` fibre maps forming a
smooth map from the pullback bundle `g*V` to a bundle `V'` over `X`. A linear map of bundle tests
given by `s ↦ (x ↦ ϕ x (s (g x)))` is continuous as soon as it sends the tests supported in each
compact set to tests supported in a fixed compact set
(`TauCeti.BundleTest.continuous_of_apply_eq_pullback`): on sections it is the pullback along `g`
followed by the fibre maps, both continuous for the compact derivative topologies. In
particular a smooth family of fibrewise linear maps `ϕ x : V x → W x` acts on bundle tests as the
continuous linear map `s ↦ (x ↦ ϕ x (s x))` (`TauCeti.BundleTest.mapCLM`), functorially in `ϕ`
(`TauCeti.BundleTest.mapCLM_id`, `TauCeti.BundleTest.mapCLM_mapCLM`). For a bundle which is
also a vector bundle over a normed field extension `𝕜` of `ℝ`, multiplication of tests by a
constant `c : 𝕜` is the action of the smooth bundle map `v ↦ c v`
(`TauCeti.BundleTest.mapCLM_distribSMul_toLinearMap`), so it is continuous.
-/

public noncomputable section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞ω} {V W : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle n F V I] [ContMDiffVectorBundle n G W I] [IsManifold I n M]
  (φ : ∀ x, V x ≃ₗ[ℝ] W x)
  (hφ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) n
    (fun p : TotalSpace F V ↦ (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace G W)))
  (hφ' : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, F)) n
    (fun p : TotalSpace G W ↦ (⟨p.proj, (φ p.proj).symm p.snd⟩ : TotalSpace F V)))
  {ι : Type*} (e : ι → Trivialization F (π F V)) (d : ι → Trivialization G (π G W))
  [∀ i, MemTrivializationAtlas (e i)] [∀ i, MemTrivializationAtlas (d i)]
  (U : ι → Opens M) (he : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hd : ∀ i, (U i : Set M) ⊆ (d i).baseSet)
  (A : ∀ i, C^n⟮I, U i; 𝓘(ℝ, F →L[ℝ] G), F →L[ℝ] G⟯)
  (B : ∀ i, C^n⟮I, U i; 𝓘(ℝ, G →L[ℝ] F), G →L[ℝ] F⟯)
  (hA : ∀ i s (x : U i), (d i).frameCoordinates (hd i) (mapEquiv φ hφ hφ' s) x =
    A i x ((e i).frameCoordinates (he i) s x))
  (hB : ∀ i s (x : U i), (e i).frameCoordinates (he i) ((mapEquiv φ hφ hφ').symm s) x =
    B i x ((d i).frameCoordinates (hd i) s x))

include A hA in
/-- Smooth linear frame expressions in common frames make compact-support transport continuous
for the existing final locally convex topologies. -/
theorem continuous_mapCompactlySupportedEquiv :
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    Continuous (mapCompactlySupportedEquiv φ hφ hφ') := by
  let _ := frameTopology (I := I) (n := n) e U he
  let _ := frameTopology (I := I) (n := n) d U hd
  let _ := compactlySupportedTopology (I := I) (n := n) e U he
  let _ := compactlySupportedTopology (I := I) (n := n) d U hd
  let _ := isTopologicalAddGroup_compactlySupportedTopology (I := I) (n := n) d U hd
  let _ := continuousSMul_compactlySupportedTopology (I := I) (n := n) d U hd
  let _ := locallyConvexSpace_compactlySupportedTopology (I := I) (n := n) d U hd
  apply (continuous_compactlySupportedTopology_iff e U he
    (mapCompactlySupportedEquiv φ hφ hφ').toLinearMap).2
  intro K
  exact ((continuous_ofSupportedIn (I := I) (n := n) d U hd K).comp
    (continuous_mapSupportedInEquiv φ hφ hφ' e d U he hd A hA K)).congr fun s ↦
    (mapCompactlySupportedEquiv_ofSupportedIn φ hφ hφ' K s).symm

include B hB in
/-- Inverse smooth linear frame expressions give continuous inverse compact-support transport. -/
theorem continuous_mapCompactlySupportedEquiv_symm :
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    Continuous (mapCompactlySupportedEquiv φ hφ hφ').symm := by
  rw [mapCompactlySupportedEquiv_symm]
  apply continuous_mapCompactlySupportedEquiv (fun x ↦ (φ x).symm) hφ'
    (by simpa only [LinearEquiv.symm_symm] using hφ) d e U hd he B
  intro i s x
  simpa only [mapEquiv_symm] using hB i s x

include A B hA hB in
/-- Fibre transport as a continuous linear equivalence for the existing final locally convex
compact-support topologies, in arbitrary common frame domains and at every order. -/
def mapCompactlySupportedCLE :
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    compactlySupported I F n V ≃L[ℝ] compactlySupported I G n W := by
  let _ := compactlySupportedTopology (I := I) (n := n) e U he
  let _ := compactlySupportedTopology (I := I) (n := n) d U hd
  exact ContinuousLinearEquiv.mk (mapCompactlySupportedEquiv φ hφ hφ')
    (continuous_mapCompactlySupportedEquiv φ hφ hφ' e d U he hd A hA)
    (continuous_mapCompactlySupportedEquiv_symm φ hφ hφ' e d U he hd B hB)

/-- The continuous compact-support equivalence has exactly the original algebraic transport. -/
@[simp]
theorem mapCompactlySupportedCLE_toLinearEquiv :
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    (mapCompactlySupportedCLE φ hφ hφ' e d U he hd A B hA hB).toLinearEquiv =
      mapCompactlySupportedEquiv φ hφ hφ' := by
  unfold mapCompactlySupportedCLE
  rfl

/-- Forward compact-support evaluation is the original fibrewise linear equivalence. -/
@[simp]
theorem mapCompactlySupportedCLE_apply (s : compactlySupported I F n V) (x : M) :
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    (mapCompactlySupportedCLE φ hφ hφ' e d U he hd A B hA hB s).val x = φ x (s.val x) := by
  let _ := compactlySupportedTopology (I := I) (n := n) e U he
  let _ := compactlySupportedTopology (I := I) (n := n) d U hd
  simpa only [mapCompactlySupportedCLE, ContinuousLinearEquiv.coe_mk, mapEquiv_apply] using
    congrFun (congrArg DFunLike.coe (coe_mapCompactlySupportedEquiv φ hφ hφ' s)) x

/-- Inverse compact-support evaluation is the original inverse fibrewise equivalence. -/
@[simp]
theorem mapCompactlySupportedCLE_symm_apply (s : compactlySupported I G n W) (x : M) :
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    ((mapCompactlySupportedCLE φ hφ hφ' e d U he hd A B hA hB).symm s).val x =
      (φ x).symm (s.val x) := by
  let _ := compactlySupportedTopology (I := I) (n := n) e U he
  let _ := compactlySupportedTopology (I := I) (n := n) d U hd
  have h := mapCompactlySupportedCLE_toLinearEquiv φ hφ hφ' e d U he hd A B hA hB
  rw [← ContinuousLinearEquiv.coe_symm_toLinearEquiv, h]
  simpa only [mapEquiv_symm, mapEquiv_apply] using
    congrFun (congrArg DFunLike.coe (coe_mapCompactlySupportedEquiv_symm φ hφ hφ' s)) x

/-- Continuous compact transport commutes with the existing fixed-compact stage inclusion. -/
@[simp]
theorem mapCompactlySupportedCLE_ofSupportedIn (K : Compacts M)
    (s : supportedIn I F n V K) :
    let _ := frameTopology (I := I) (n := n) e U he
    let _ := frameTopology (I := I) (n := n) d U hd
    let _ := compactlySupportedTopology (I := I) (n := n) e U he
    let _ := compactlySupportedTopology (I := I) (n := n) d U hd
    mapCompactlySupportedCLE φ hφ hφ' e d U he hd A B hA hB (ofSupportedIn K s) =
      ofSupportedIn K (mapSupportedInCLE φ hφ hφ' e d U he hd A B hA hB K s) := by
  let _ := frameTopology (I := I) (n := n) e U he
  let _ := frameTopology (I := I) (n := n) d U hd
  let _ := compactlySupportedTopology (I := I) (n := n) e U he
  let _ := compactlySupportedTopology (I := I) (n := n) d U hd
  rw [← ContinuousLinearEquiv.coe_toLinearEquiv, mapCompactlySupportedCLE_toLinearEquiv,
    ← ContinuousLinearEquiv.coe_toLinearEquiv, mapSupportedInCLE_toLinearEquiv]
  exact mapCompactlySupportedEquiv_ofSupportedIn φ hφ hφ' K s

end ContMDiffSection


namespace TauCeti.BundleTest

open ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [LocallyCompactSpace E] [IsManifold I ∞ M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {V W : M → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
  {ι : Type*} (e : ι → Trivialization F (π F V)) (d : ι → Trivialization G (π G W))
  [∀ i, MemTrivializationAtlas (e i)] [∀ i, MemTrivializationAtlas (d i)]
  (U : ι → Opens M) (he : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hd : ∀ i, (U i : Set M) ⊆ (d i).baseSet)
  (hcover : ∀ x : M, ∃ i, x ∈ U i)

variable (φ : ∀ x, V x ≃ₗ[ℝ] W x)
  (hφ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, φ p.proj p.snd⟩ : TotalSpace G W)))
  (hφ' : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, F)) ∞
    (fun p : TotalSpace G W ↦ (⟨p.proj, (φ p.proj).symm p.snd⟩ : TotalSpace F V)))
  (A : ∀ i, C^∞⟮I, U i; 𝓘(ℝ, F →L[ℝ] G), F →L[ℝ] G⟯)
  (B : ∀ i, C^∞⟮I, U i; 𝓘(ℝ, G →L[ℝ] F), G →L[ℝ] F⟯)
  (hA : ∀ i s (x : U i), (d i).frameCoordinates (hd i) (mapEquiv φ hφ hφ' s) x =
    A i x ((e i).frameCoordinates (he i) s x))
  (hB : ∀ i s (x : U i), (e i).frameCoordinates (he i) ((mapEquiv φ hφ hφ').symm s) x =
    B i x ((d i).frameCoordinates (hd i) s x))

include A B hA hB in
/-- Smooth fibre transport with smooth linear frame expressions in both directions is a
real continuous linear equivalence on the existing native bundle-test spaces. -/
def mapCLE : BundleTest I F V ≃L[ℝ] BundleTest I G W := by
  let _ := compactlySupportedTopology (I := I) (n := ∞) e U he
  let _ := compactlySupportedTopology (I := I) (n := ∞) d U hd
  exact ((ofCompactlySupportedCLE (I := I) e U he hcover).symm.trans
    (mapCompactlySupportedCLE (I := I) (n := ∞) φ hφ hφ' e d U he hd A B hA hB)).trans
      (ofCompactlySupportedCLE (I := I) d U hd hcover)

/-- Native transport retains the original algebraic maps and the original carrier wrappers. -/
@[simp]
theorem mapCLE_toLinearEquiv :
    (mapCLE e d U he hd hcover φ hφ hφ' A B hA hB).toLinearEquiv =
      (((ofCompactlySupported I F V).symm.trans (mapCompactlySupportedEquiv φ hφ hφ')).trans
        (ofCompactlySupported I G W)) := by
  simp only [mapCLE, ContinuousLinearEquiv.trans_toLinearEquiv,
    ContinuousLinearEquiv.toLinearEquiv_symm, ofCompactlySupportedCLE_toLinearEquiv,
    mapCompactlySupportedCLE_toLinearEquiv]

/-- Native transport evaluates by the given fibrewise linear equivalence. -/
@[simp]
theorem mapCLE_apply (s : BundleTest I F V) (x : M) :
    mapCLE e d U he hd hcover φ hφ hφ' A B hA hB s x = φ x (s x) := by
  simp only [mapCLE, ContinuousLinearEquiv.trans_apply, ofCompactlySupportedCLE_apply,
    mapCompactlySupportedCLE_apply, ofCompactlySupportedCLE_symm_apply]

/-- Inverse native transport evaluates by the inverse fibrewise linear equivalence. -/
@[simp]
theorem mapCLE_symm_apply (s : BundleTest I G W) (x : M) :
    (mapCLE e d U he hd hcover φ hφ hφ' A B hA hB).symm s x = (φ x).symm (s x) := by
  simp only [mapCLE, ContinuousLinearEquiv.symm_trans_apply, ofCompactlySupportedCLE_apply,
    ContinuousLinearEquiv.symm_symm, mapCompactlySupportedCLE_symm_apply,
    ofCompactlySupportedCLE_symm_apply]

/-- Native fibrewise equivalence transport preserves closed support exactly. -/
theorem tsupport_mapCLE (s : BundleTest I F V) :
    closure {x | mapCLE e d U he hd hcover φ hφ hφ' A B hA hB s x ≠ 0} =
      closure {x | s x ≠ 0} := by
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, mapCLE_apply, LinearEquiv.map_ne_zero_iff]

/-! ### Pointwise operations along a smooth map -/

section Pullback

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [LocallyCompactSpace EX]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {V' : X → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
  [∀ x, TopologicalSpace (V' x)] [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V']
  [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' IX]

/-- **Continuity of pointwise operations along a smooth map.** Let `g : X → M` be a smooth map and
`ϕ x : V (g x) → V' x` fibre maps which form a smooth map from the pullback bundle `g*V` to `V'`.
A linear map `T` from the bundle tests of `V` to those of `V'` given by `(T s)(x) = ϕ x (s (g x))`
is continuous for the test topologies, provided it sends the tests supported in each compact set
to tests supported in a fixed compact set. -/
theorem continuous_of_apply_eq_pullback (g : C^∞⟮IX, X; I, M⟯)
    (ϕ : ∀ x, ((ContinuousMap.ofClass g) *ᵖ V) x → V' x)
    (hϕ : ContMDiff (IX.prod 𝓘(ℝ, F)) (IX.prod 𝓘(ℝ, F')) ∞
      (fun p : TotalSpace F ((ContinuousMap.ofClass g) *ᵖ V) ↦
        (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F' V')))
    (T : BundleTest I F V →ₗ[ℝ] BundleTest IX F' V') (hT : ∀ s x, T s x = ϕ x (s (g x)))
    (hsupp : ∀ K : Compacts M, ∃ L : Compacts X, ∀ s : BundleTest I F V,
      closure {x | s x ≠ 0} ⊆ K → closure {x | T s x ≠ 0} ⊆ L) :
    Continuous T := by
  let e : M → Trivialization F (π F V) := fun x ↦ trivializationAt F V x
  let U : M → Opens M := fun x ↦ ⟨_, (e x).open_baseSet⟩
  let eX := fun x ↦ (e x).pullback (ContinuousMap.ofClass g)
  let UX := fun x ↦ Opens.comap (ContinuousMap.ofClass g) (U x)
  have hUX : ∀ x, (UX x : Set X) ⊆ (eX x).baseSet := fun _ _ hx ↦ hx
  let e' := fun x : X ↦ trivializationAt F' V' x
  let U' : X → Opens X := fun x ↦ ⟨_, (e' x).open_baseSet⟩
  let _ := frameTopology (I := I) (n := ∞) e U fun _ ↦ subset_rfl
  let _ := frameTopology (I := IX) (n := ∞) eX UX hUX
  let _ := frameTopology (I := IX) (n := ∞) e' U' fun _ ↦ subset_rfl
  -- On sections, `T` is the pullback along `g` followed by the fibre maps `ϕ`, continuous for the
  -- frame topologies.
  have hP : Continuous fun s : Cₛ^∞⟮I; F, V⟯ ↦ ContMDiffSection.map ϕ hϕ (s.pullback g) :=
    (continuous_map_frameTopology _ _ eX UX hUX e' U' (fun _ ↦ subset_rfl)
      fun x ↦ ⟨g x, mem_baseSet_trivializationAt F V (g x)⟩).comp
      (continuous_pullback_frameTopology e U (fun _ ↦ subset_rfl) g)
  -- It sends the stage of tests supported in `K` into the stage of sections supported in `L`.
  refine (continuous_iff_continuous_comp _).2 fun K ↦ ?_
  obtain ⟨L, hL⟩ := hsupp K
  refine ((continuous_ofSupportedIn (F := F') L).comp
    ((hP.comp continuous_subtypeVal).subtype_mk fun s ↦ mem_supportedIn.2 ?_)).congr fun s ↦ ?_
  · have hs : closure {x | ofCompactlySupported I F V (ofSupportedIn K s) x ≠ 0} ⊆ K := by
      simpa [tsupport_def] using mem_supportedIn.1 s.property
    rw [Function.comp_apply, tsupport_def]
    refine (closure_mono fun x hx ↦ ?_).trans (hL _ hs)
    rw [Set.mem_ofPred_eq, ContMDiffSection.map_apply] at hx
    simpa [hT, pullback_apply] using hx
  · ext x
    refine Eq.trans ?_ (hT _ x).symm
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply, ofSupportedIn_apply,
      ContMDiffSection.map_apply]
    -- The fibre of `g*V` at `x` is `V (g x)`.
    erw [pullback_apply]

end Pullback

/-! ### Smooth bundle maps acting on tests -/

section Map

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W I]
  (ϕ : ∀ x, V x →ₗ[ℝ] W x)
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, G)) ∞
    (fun p : TotalSpace F V ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace G W)))

/-- The linear map underlying `TauCeti.BundleTest.mapCLM`. -/
private def mapLinearMap : BundleTest I F V →ₗ[ℝ] BundleTest I G W :=
  (ofCompactlySupported I G W).toLinearMap ∘ₗ
    ContMDiffSection.mapCompactlySupported ϕ hϕ ∘ₗ (ofCompactlySupported I F V).symm.toLinearMap

omit [LocallyCompactSpace E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffVectorBundle ∞ G W I] in
private theorem mapLinearMap_apply (s : BundleTest I F V) (x : M) :
    mapLinearMap ϕ hϕ s x = ϕ x (s x) := by
  simp only [mapLinearMap, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun (ContMDiffSection.coe_mapCompactlySupported _ _ _) _).trans
    (ContMDiffSection.mapLinearMap_apply _ _ _ _)

/-- A **smooth bundle map acting on bundle tests**: a smooth family of fibrewise linear maps
`ϕ x : V x → W x` sends a test `s` of `V` to the test `x ↦ ϕ x (s x)` of `W`. It is a continuous
linear map for the test topologies, as the case `g = id` of
`TauCeti.BundleTest.continuous_of_apply_eq_pullback`. -/
def mapCLM : BundleTest I F V →L[ℝ] BundleTest I G W where
  toLinearMap := mapLinearMap ϕ hϕ
  cont := by
    -- The pullback `id*V` along the identity has the fibres of `V` by definition, so `ϕ` is also
    -- a smooth map out of it, and `s (ContMDiffMap.id x)` is `s x` by definition.
    exact continuous_of_apply_eq_pullback ContMDiffMap.id (fun x v ↦ ϕ x v)
      (hϕ.comp (Bundle.Pullback.contMDiff_lift (F := F) (E := V)
        (ContinuousMap.ofClass (ContMDiffMap.id : C^∞⟮I, M; I, M⟯)) contMDiff_id))
      _ (mapLinearMap_apply ϕ hϕ) fun K ↦ ⟨K, fun s hs ↦ (closure_mono fun x ↦
        mt fun h ↦ (mapLinearMap_apply ϕ hϕ s x).trans (by rw [h, map_zero])).trans hs⟩

@[simp]
theorem mapCLM_apply (s : BundleTest I F V) (x : M) : mapCLM ϕ hϕ s x = ϕ x (s x) :=
  mapLinearMap_apply ϕ hϕ s x

/-- A smooth bundle map with injective fibre maps keeps supports: `mapCLM ϕ hϕ s` vanishes exactly
where `s` does. -/
theorem support_mapCLM (hinj : ∀ x, Function.Injective (ϕ x)) (s : BundleTest I F V) :
    {x | mapCLM ϕ hϕ s x ≠ 0} = {x | s x ≠ 0} :=
  Set.ext fun x ↦ by simp only [Set.mem_ofPred_eq, mapCLM_apply, map_ne_zero_iff _ (hinj x)]

/-- A smooth bundle map does not enlarge the support of a test. -/
theorem closure_mapCLM_ne_zero_subset (s : BundleTest I F V) :
    closure {x | mapCLM ϕ hϕ s x ≠ 0} ⊆ closure {x | s x ≠ 0} :=
  closure_mono fun x hx h ↦ hx (by rw [mapCLM_apply, h, map_zero])

/-- The identity bundle map acts as the identity on tests. -/
@[simp]
theorem mapCLM_id (s : BundleTest I F V) :
    mapCLM (fun x ↦ (LinearMap.id : V x →ₗ[ℝ] V x)) contMDiff_id s = s :=
  BundleTest.ext fun x ↦ by rw [mapCLM_apply, LinearMap.id_apply]

/-- Acting on tests by a smooth bundle map `ϕ` and then by `ψ` is acting by the family
`x ↦ ψ x ∘ ϕ x`. -/
theorem mapCLM_mapCLM {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
    [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')] [FiberBundle G' W']
    [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' I] (ψ : ∀ x, W x →ₗ[ℝ] W' x)
    (hψ : ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) ∞
      (fun p : TotalSpace G W ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace G' W')))
    (s : BundleTest I F V) :
    mapCLM ψ hψ (mapCLM ϕ hϕ s) = mapCLM (fun x ↦ (ψ x).comp (ϕ x)) (hψ.comp hϕ) s :=
  BundleTest.ext fun x ↦ by simp only [mapCLM_apply, LinearMap.comp_apply]

end Map

/-! ### Constant multiples of tests -/

section ConstSMul

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, IsScalarTower ℝ 𝕜 (V x)] [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle 𝕜 F V]

variable [LocallyCompactSpace E] [IsManifold I ∞ M] [ContMDiffVectorBundle ∞ F V I]

/-- Multiplication of tests by a constant `c` is the action of the smooth bundle map `v ↦ c v`. -/
theorem mapCLM_distribSMul_toLinearMap (c : 𝕜) (s : BundleTest I F V) :
    mapCLM (fun x ↦ DistribSMul.toLinearMap ℝ (V x) c)
      (contMDiff_distribSMul_toLinearMap I F V c) s = c • s :=
  BundleTest.ext fun x ↦ by
    rw [mapCLM_apply, smul_apply_of_normedAlgebra, DistribSMul.toLinearMap_apply]

/-- Multiplication by a constant of a normed field extension of `ℝ` acting on the bundle is
continuous on tests. -/
instance (priority := low) instContinuousConstSMulOfNormedAlgebra :
    ContinuousConstSMul 𝕜 (BundleTest I F V) :=
  ⟨fun c ↦ (mapCLM _ (contMDiff_distribSMul_toLinearMap I F V c)).continuous.congr
    (mapCLM_distribSMul_toLinearMap c)⟩

end ConstSMul

end TauCeti.BundleTest
