/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Continuous
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic

/-!
# Smooth equivalences of lifts of the orthonormal frame bundle

An equivalence `φ : s ≃ t` of lifts of the orthonormal frame bundle
(`TauCeti.OrthonormalFrameLift.Equiv`), for example of `Spinᶜ` structures, is an equivalence of the
underlying principal bundles which commutes with the frame maps. It is `C^n` when its map of total
spaces is. The `C^n` equivalences of lifts contain the identities and are closed under inverses and
composites, because the `C^n` equivalences of principal bundles are.

## Main results

* `TauCeti.OrthonormalFrameLift.Equiv.contMDiff_fiberwiseMap_refl`,
  `TauCeti.OrthonormalFrameLift.Equiv.contMDiff_fiberwiseMap_symm`,
  `TauCeti.OrthonormalFrameLift.Equiv.contMDiff_fiberwiseMap_trans`: identities, inverses and
  composites of `C^n` equivalences of lifts are `C^n`.
-/

public section

open Bundle Manifold
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.OrthonormalFrameLift.Equiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ∞ω}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {F : Type*} {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  {n : ℕ} {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {s t u : OrthonormalFrameLift F E n G ρ}

/-- The identity equivalence of a lift is `C^k`. -/
theorem contMDiff_fiberwiseMap_refl :
    ContMDiff (IB.prod IG) (IB.prod IG) k
      (fiberwiseMap (F := G) (F' := G) fun b ↦ (Equiv.refl s).toEquiv b) := by
  rw [refl_toPrincipalBundleEquiv]
  exact PrincipalBundle.Equiv.contMDiff_fiberwiseMap_refl

/-- The inverse of a `C^k` equivalence of lifts is `C^k`. -/
theorem contMDiff_fiberwiseMap_symm [LieGroup IG k G] (φ : s.Equiv t)
    (hφ : ContMDiff (IB.prod IG) (IB.prod IG) k
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b)) :
    ContMDiff (IB.prod IG) (IB.prod IG) k
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.symm.toEquiv b) := by
  rw [symm_toPrincipalBundleEquiv]
  exact φ.toPrincipalBundleEquiv.contMDiff_fiberwiseMap_symm hφ

/-- The composite of two `C^k` equivalences of lifts is `C^k`. -/
theorem contMDiff_fiberwiseMap_trans (φ : s.Equiv t) (ψ : t.Equiv u)
    (hφ : ContMDiff (IB.prod IG) (IB.prod IG) k
      (fiberwiseMap (F := G) (F' := G) fun b ↦ φ.toEquiv b))
    (hψ : ContMDiff (IB.prod IG) (IB.prod IG) k
      (fiberwiseMap (F := G) (F' := G) fun b ↦ ψ.toEquiv b)) :
    ContMDiff (IB.prod IG) (IB.prod IG) k
      (fiberwiseMap (F := G) (F' := G) fun b ↦ (φ.trans ψ).toEquiv b) := by
  rw [trans_toPrincipalBundleEquiv]
  exact φ.toPrincipalBundleEquiv.contMDiff_fiberwiseMap_trans ψ.toPrincipalBundleEquiv hφ hψ

end TauCeti.OrthonormalFrameLift.Equiv
