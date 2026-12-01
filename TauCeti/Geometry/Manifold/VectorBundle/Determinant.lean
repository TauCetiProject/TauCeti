/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.ExteriorPowerDual
public import TauCeti.Topology.VectorBundle.Determinant
public import TauCeti.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Topology.VectorBundle.Dual

/-!
# Determinant lines of `C^n` vector bundles

Let `E → B` be a vector bundle over a manifold, with finite-dimensional model fibre `F` of
dimension `r`. Its determinant line `det E = ⋀ʳ E` is `TauCeti.DetBundle 𝕜 F E`, whose coordinate
changes are the determinants of those of `E` (`TauCeti.DetBundle.coordChangeL_trivialization`).
Since the determinant is a polynomial in the matrix entries, the determinant line of a `C^n`
vector bundle is a `C^n` line bundle (`TauCeti.DetBundle.contMDiffVectorBundle`). Over `ℂ` with
`n = ∞`, the determinant line of a holomorphic vector bundle is a holomorphic line bundle.

The determinant line of the dual bundle `V^* = (x ↦ V x →L[𝕜] 𝕜)` of a vector bundle `V` with
model fibre `F` of dimension `r` is the bundle of top-degree forms on `V`, Mathlib's bundle
`x ↦ V x [⋀^Fin r]→L[𝕜] 𝕜` of continuous alternating maps into the trivial line. On each fibre
the identification `TauCeti.DetBundle.dualAlternatingEquiv` sends `φ₁ ∧ ⋯ ∧ φᵣ` to the form
`v ↦ det (φⱼ (vᵢ))` (`TauCeti.DetBundle.dualAlternatingEquiv_ιMulti_apply`); it is
`exteriorPower.continuousPairingDualEquiv`, the exterior power pairing
`⋀ʳ (V_x^*) ≃ (⋀ʳ V_x)^*`. In the trivializations of the two bundles induced by one trivialization
of `V`, it is multiplication by a fixed top-degree form on the model fibre
(`TauCeti.DetBundle.trivializationAt_dualAlternatingEquiv`). Hence it is a `C^n` diffeomorphism
of total spaces over the identity of the base for every `n`, with no smoothness assumption on `V`
(`TauCeti.DetBundle.dualAlternatingDiffeomorph`). For the tangent bundle of a manifold it
identifies the determinant line of the cotangent bundle with the canonical bundle.

## Main declarations

* `TauCeti.DetBundle.contMDiffVectorBundle`: the determinant line of a `C^n` vector bundle is
  `C^n`.
* `TauCeti.DetBundle.dualAlternatingEquiv`: `det (V_x^*)` is the line of top-degree forms on `V_x`.
* `TauCeti.DetBundle.dualAlternatingDiffeomorph`: the determinant line of `V^*` is the bundle of
  top-degree forms on `V`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3.
* N. Bourbaki, *Algebra I*, Chapter III, §11 (duality in the exterior algebra).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.DetBundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-! ### The `C^n` structure -/

section ContMDiff

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] {n : ℕ∞ω}
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContMDiffVectorBundle n F E IB]

/-- The coordinate changes of the determinant line, the determinants of those of `E`, are `C^n`
when those of `E` are. -/
instance vectorPrebundle.isContMDiff : (vectorPrebundle 𝕜 F E).IsContMDiff IB n where
  exists_contMDiffCoordChange := by
    intro _ he₁ _ he₂
    obtain ⟨e, _, rfl⟩ := mem_pretrivializationAtlas_vectorPrebundle.mp he₁
    obtain ⟨e', _, rfl⟩ := mem_pretrivializationAtlas_vectorPrebundle.mp he₂
    simp only [pretrivialization_baseSet]
    refine ⟨fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F).det • ContinuousLinearMap.id 𝕜 𝕜,
      ((ContDiff.contMDiff (ContinuousLinearMap.contDiff_det (E := F) (r := n))).comp_contMDiffOn
        (contMDiffOn_coordChangeL e e')).smul contMDiffOn_const, fun x ⟨hx, hx'⟩ c ↦ ?_⟩
    rw [pretrivialization_symm_apply e hx, pretrivialization_apply_mk e' hx',
      chartCoord_chartCoord_symm, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]

/-- **The determinant line of a `C^n` vector bundle is a `C^n` line bundle.** Over `ℂ` with
`n = ∞`, the determinant line of a holomorphic vector bundle is a holomorphic line bundle. -/
instance contMDiffVectorBundle : ContMDiffVectorBundle n 𝕜 (DetBundle 𝕜 F E) IB :=
  (vectorPrebundle 𝕜 F E).contMDiffVectorBundle IB

end ContMDiff

/-! ### The determinant line of the dual bundle -/

section Dual

variable {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle 𝕜 F V]

variable (𝕜 F V) in
/-- **The determinant line of the dual is the line of top-degree forms.** Over `x`, the
determinant line `⋀ʳ (V_x^*)` of the dual of a vector bundle `V` of rank `r` is identified with
the continuous alternating `r`-forms on `V_x` by the exterior power pairing
`exteriorPower.continuousPairingDualEquiv`, which sends `φ₁ ∧ ⋯ ∧ φᵣ` to `v ↦ det (φⱼ (vᵢ))`
(`TauCeti.DetBundle.dualAlternatingEquiv_ιMulti_apply`). -/
def dualAlternatingEquiv (x : B) :
    DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x ≃L[𝕜]
      V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜 :=
  haveI := VectorBundle.isTopologicalAddGroup 𝕜 F V x
  haveI := VectorBundle.continuousSMul 𝕜 F V x
  haveI := FiberBundle.t2Space F V x
  haveI := VectorBundle.finiteDimensional 𝕜 F V x
  let e := linearEquiv 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x ≪≫ₗ
    exteriorPower.continuousPairingDualEquiv 𝕜 (V x) (finCongr ContinuousLinearMap.dual_finrank_eq)
  haveI : FiniteDimensional 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x) :=
    Module.finite_of_finrank_eq_succ (finrank_eq_one 𝕜 _ _ x)
  haveI : FiniteDimensional 𝕜 (V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) := e.finiteDimensional
  haveI := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
  e.toContinuousLinearEquivOfIsModuleTopology

/-- `TauCeti.DetBundle.dualAlternatingEquiv` sends `φ₁ ∧ ⋯ ∧ φᵣ` to the form
`v ↦ det (φⱼ (vᵢ))`. -/
@[simp]
theorem dualAlternatingEquiv_ιMulti_apply (x : B)
    (φ : Fin (finrank 𝕜 (F →L[𝕜] 𝕜)) → V x →L[𝕜] 𝕜) (v : Fin (finrank 𝕜 F) → V x) :
    dualAlternatingEquiv 𝕜 F V x (exteriorPower.ιMulti 𝕜 _ φ) v =
      (Matrix.of fun i j ↦ φ j (v (Fin.cast ContinuousLinearMap.dual_finrank_eq i))).det := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F V x
  have := VectorBundle.continuousSMul 𝕜 F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional 𝕜 F V x
  unfold dualAlternatingEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  -- `TauCeti.DetBundle.linearEquiv` is the identity of the fibre, so the composite applied to the
  -- wedge is the pairing applied to it.
  exact exteriorPower.continuousPairingDualEquiv_ιMulti_apply _ φ v

/-- In the trivializations induced by the preferred trivialization of `V` at `a`,
`TauCeti.DetBundle.dualAlternatingEquiv` is multiplication by a fixed top-degree form on the model
fibre: the form corresponding to the generator `(TauCeti.DetBundle.modelCoord (F →L[𝕜] 𝕜)).symm 1`
of the determinant line of the dual model fibre. -/
theorem trivializationAt_dualAlternatingEquiv (a : B) {x : B}
    (hx : x ∈ (trivializationAt F V a).baseSet)
    (ξ : DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) x) :
    (trivializationAt (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
        (fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) a ⟨x, dualAlternatingEquiv 𝕜 F V x ξ⟩).2 =
      (trivializationAt 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜)) a ⟨x, ξ⟩).2 •
        exteriorPower.continuousPairingDualEquiv 𝕜 F
          (finCongr ContinuousLinearMap.dual_finrank_eq) ((modelCoord (F →L[𝕜] 𝕜)).symm 1) := by
  have := VectorBundle.isTopologicalAddGroup 𝕜 F V x
  have := VectorBundle.continuousSMul 𝕜 F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional 𝕜 F V x
  set e := trivializationAt F V a
  set e' := trivializationAt (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜) a
  have hx' : x ∈ e'.baseSet := (mem_dual_trivializationAt_baseSet V a).2 hx
  -- The dual chart at `x` is precomposition with the inverse of the chart of `V`.
  have he' : (e'.linearEquivAt 𝕜 x hx').toLinearMap =
      (ContinuousLinearMap.precomp 𝕜 (e.symmL 𝕜 x)).toLinearMap := by
    ext ψ : 1
    simp [e', e, Trivialization.linearEquivAt_apply]
  rw [trivializationAt_eq, trivialization_apply_mk e' hx', chartCoord_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd]
  dsimp only
  have hη : (e'.linearEquivAt 𝕜 x hx').exteriorPower _ (linearEquiv 𝕜 _ _ x ξ) =
      exteriorPower.map _ (ContinuousLinearMap.precomp 𝕜 (e.symmL 𝕜 x)).toLinearMap
        (linearEquiv 𝕜 _ _ x ξ) := by
    rw [← he']
    exact LinearMap.congr_fun (LinearEquiv.exteriorPower_toLinearMap _ _) _
  rw [hη, ← map_smul, ← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply,
    exteriorPower.continuousPairingDualEquiv_map_precomp]
  unfold dualAlternatingEquiv
  simp only [LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology, LinearEquiv.trans_apply, e]

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] {n : ℕ∞ω}

/-- The identification of the determinant line of `V^*` with the top-degree forms on `V` is `C^n`
on total spaces for every `n`: in the induced trivializations it is a constant linear map. -/
theorem contMDiff_dualAlternatingEquiv :
    ContMDiff (IB.prod 𝓘(𝕜, 𝕜)) (IB.prod 𝓘(𝕜, F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)) n
      (fun p : TotalSpace 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜)) ↦
        TotalSpace.mk' (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
          (E := fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) p.proj
          (dualAlternatingEquiv 𝕜 F V p.proj p.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun x ξ ↦ dualAlternatingEquiv 𝕜 F V x ξ)
    (ContinuousLinearMap.toSpanSingleton 𝕜 (exteriorPower.continuousPairingDualEquiv 𝕜 F
      (finCongr ContinuousLinearMap.dual_finrank_eq) ((modelCoord (F →L[𝕜] 𝕜)).symm 1)))
    fun a x hx ξ ↦ by
      rw [ContinuousLinearMap.toSpanSingleton_apply]
      exact trivializationAt_dualAlternatingEquiv a (by simpa using hx.2) ξ

variable (𝕜 F V IB n) in
/-- **The determinant line of the dual bundle is the bundle of top-degree forms.** For a vector
bundle `V` of rank `r` over a manifold, the fibrewise identifications
`TauCeti.DetBundle.dualAlternatingEquiv` of `⋀ʳ (V_x^*)` with the continuous alternating `r`-forms
on `V_x` form a `C^n` diffeomorphism of total spaces over the identity of the base, for every `n`.
For the tangent bundle of a complex manifold and `n = ∞` this identifies the determinant line of
the holomorphic cotangent bundle with the holomorphic canonical bundle. -/
def dualAlternatingDiffeomorph :
    TotalSpace 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜)) ≃ₘ^n⟮IB.prod 𝓘(𝕜, 𝕜),
      IB.prod 𝓘(𝕜, F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)⟯
      TotalSpace (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
        (fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜) :=
  bundleDiffeomorph (dualAlternatingEquiv 𝕜 F V) contMDiff_dualAlternatingEquiv

/-- `TauCeti.DetBundle.dualAlternatingDiffeomorph` applies `TauCeti.DetBundle.dualAlternatingEquiv`
in each fibre. -/
@[simp]
theorem dualAlternatingDiffeomorph_apply
    (p : TotalSpace 𝕜 (DetBundle 𝕜 (F →L[𝕜] 𝕜) (fun x ↦ V x →L[𝕜] 𝕜))) :
    dualAlternatingDiffeomorph 𝕜 F V IB n p = ⟨p.proj, dualAlternatingEquiv 𝕜 F V p.proj p.snd⟩ :=
  bundleDiffeomorph_apply _ _ p

/-- The inverse of `TauCeti.DetBundle.dualAlternatingDiffeomorph` applies the inverse of
`TauCeti.DetBundle.dualAlternatingEquiv` in each fibre. -/
@[simp]
theorem dualAlternatingDiffeomorph_symm_apply
    (p : TotalSpace (F [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)
      (fun x ↦ V x [⋀^Fin (finrank 𝕜 F)]→L[𝕜] 𝕜)) :
    (dualAlternatingDiffeomorph 𝕜 F V IB n).symm p =
      ⟨p.proj, (dualAlternatingEquiv 𝕜 F V p.proj).symm p.snd⟩ :=
  bundleDiffeomorph_symm_apply _ _ p

end Dual

end TauCeti.DetBundle
