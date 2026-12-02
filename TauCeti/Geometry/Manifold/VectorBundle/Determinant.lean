/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Topology.VectorBundle.Determinant.Dual

/-!
# Determinant lines of `C^n` vector bundles

Let `E → B` be a vector bundle over a manifold, with finite-dimensional model fibre `F` of
dimension `r`. Its determinant line `det E = ⋀ʳ E` is `TauCeti.DetBundle 𝕜 F E`, whose coordinate
changes are the determinants of those of `E` (`TauCeti.DetBundle.coordChangeL_trivialization`).
Since the determinant is a polynomial in the matrix entries, the determinant line of a `C^n`
vector bundle is a `C^n` line bundle (`TauCeti.DetBundle.contMDiffVectorBundle`). Over `ℂ` with
`n = ∞`, the determinant line of a holomorphic vector bundle is a holomorphic line bundle.

The determinant line of the dual bundle `V^* = (x ↦ V x →L[𝕜] 𝕜)` of a vector bundle `V` with
model fibre `F` of dimension `r` is identified fibrewise with the top-degree forms on `V` by
`TauCeti.DetBundle.dualAlternatingEquiv`, which in the trivializations of the two bundles induced
by one trivialization of `V` is multiplication by a fixed top-degree form on the model fibre
(`TauCeti.DetBundle.trivializationAt_dualAlternatingEquiv`). Hence it is a `C^n` diffeomorphism
of total spaces over the identity of the base for every `n`, with no smoothness assumption on `V`
(`TauCeti.DetBundle.dualAlternatingDiffeomorph`). For the tangent bundle of a manifold it
identifies the determinant line of the cotangent bundle with the canonical bundle.

## Main declarations

* `TauCeti.DetBundle.contMDiffVectorBundle`: the determinant line of a `C^n` vector bundle is
  `C^n`.
* `TauCeti.DetBundle.dualAlternatingDiffeomorph`: the determinant line of `V^*` is the bundle of
  top-degree forms on `V`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3.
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
