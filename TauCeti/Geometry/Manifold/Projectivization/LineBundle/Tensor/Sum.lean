/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sum
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
public import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# Tensoring a split projective bundle by a twisting line

For a finite family of integers `k`, tensoring the split projective bundle with summands
`𝒪(k i)` by `𝒪(m)` shifts the degree of each summand by `m`. The fibre equivalence in
the preferred frames sends `v ⊗ a` to `a • v`. The same formula holds in every affine
chart, since the transition for degree `k i + m` is the product of the two transitions.
It gives an analytic diffeomorphism of total spaces over the identity, including for
the empty family of summands.

On the complex projective line this identifies the actual tensor bundle
`(𝒪(-3) ⊕ 𝒪) ⊗ 𝒪(m)` with `𝒪(m - 3) ⊕ 𝒪(m)`.

## References

* Griffiths and Harris, *Principles of Algebraic Geometry*, Ch. 0 §5 (tensor transitions).
* Huybrechts, *Complex Geometry*, §2.2.
-/

public noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization TensorProduct

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
  {ι : Type*} [Fintype ι] (k : ι → ℤ) (m : ℤ)
  [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
    TopologicalSpace ((twistSumCore k).Fiber x ⊗[𝕜] (twistCore m).Fiber x)]
  [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
    IsModuleTopology 𝕜 ((twistSumCore k).Fiber x ⊗[𝕜] (twistCore m).Fiber x)]

/-- The tensor product of a split bundle with a twisting line shifts every summand degree.
On the fibre in its preferred frame this is scalar multiplication. -/
def twistSumTensorEquiv (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistSumCore k).Fiber x ⊗[𝕜] (twistCore m).Fiber x ≃L[𝕜]
      (twistSumCore (fun i ↦ k i + m)).Fiber x :=
  haveI : IsModuleTopology 𝕜 ((twistSumCore (fun i ↦ k i + m)).Fiber x) :=
    inferInstanceAs (IsModuleTopology 𝕜 (ι → 𝕜))
  -- The identity equivalences retain the bundle fibre topologies on either side of the model map.
  (((LinearEquiv.refl 𝕜 ((twistSumCore k).Fiber x ⊗[𝕜] (twistCore m).Fiber x)).trans
    (TensorProduct.rid 𝕜 (ι → 𝕜))).trans
      (LinearEquiv.refl 𝕜 ((twistSumCore (fun i ↦ k i + m)).Fiber x)))
    |>.toContinuousLinearEquivOfIsModuleTopology

@[simp] theorem twistSumTensorEquiv_tmul (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (v : ι → 𝕜) (a : 𝕜) :
    twistSumTensorEquiv k m x (v ⊗ₜ a) = a • v := by
  simp only [twistSumTensorEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact TensorProduct.rid_tmul v a

@[simp] theorem twistSumTensorEquiv_symm_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (v : (twistSumCore (fun i ↦ k i + m)).Fiber x) :
    (twistSumTensorEquiv k m x).symm v =
      TensorProduct.tmul (M := (twistSumCore k).Fiber x) (N := (twistCore m).Fiber x)
        𝕜 v (1 : 𝕜) := by
  simp only [twistSumTensorEquiv, LinearEquiv.symm_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact TensorProduct.rid_symm_apply (R := 𝕜) v

/-- On an affine chart the fibre equivalence multiplies every coordinate by the line coordinate. -/
theorem trivializationAt_twistSumTensorEquiv_tmul {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt (ι → 𝕜) (twistSumCore (fun i ↦ k i + m)).Fiber x₀).baseSet)
    (v : ι → 𝕜) (a : 𝕜) :
    (trivializationAt (ι → 𝕜) (twistSumCore (fun i ↦ k i + m)).Fiber x₀
      ⟨x, twistSumTensorEquiv k m x (v ⊗ₜ a)⟩).2 =
      (trivializationAt 𝕜 (twistCore m).Fiber x₀ ⟨x, a⟩).2 •
      (trivializationAt (ι → 𝕜) (twistSumCore k).Fiber x₀ ⟨x, v⟩).2 := by
  rw [twistSumCore_trivializationAt_baseSet, twistSumCore_indexAt] at hx
  ext i
  simp only [twistSumTensorEquiv_tmul, twistSumCore_trivializationAt_apply_snd,
    twistCore_trivializationAt_apply_snd, twistSumCore_indexAt, twistCore_indexAt,
    Pi.smul_apply, smul_eq_mul, twistTransition_add _ _ (exists_mem_affineOpen x).choose_spec hx]
  ring

variable [CompleteSpace 𝕜]

/-- In the standard projective frames the tensor identification is the constant scalar-unit
isometry. -/
theorem inCoordinates_twistSumTensorEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt (ι → 𝕜) (twistSumCore (fun i ↦ k i + m)).Fiber x₀).baseSet) :
    ContinuousLinearMap.inCoordinates (ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜)
        (fun y ↦ (twistSumCore k).Fiber y ⊗[𝕜] (twistCore m).Fiber y)
        (ι → 𝕜) (twistSumCore (fun i ↦ k i + m)).Fiber
        x₀ x x₀ x (twistSumTensorEquiv k m x).toContinuousLinearMap =
      (ProjectiveTensor.rid 𝕜 (ι → 𝕜)).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hS : x ∈ (trivializationAt (ι → 𝕜) (twistSumCore k).Fiber x₀).baseSet := by
    simpa only [twistSumCore_trivializationAt_baseSet, twistSumCore_indexAt] using hx
  have hL : x ∈ (trivializationAt 𝕜 (twistCore m).Fiber x₀).baseSet := by
    simpa only [twistCore_trivializationAt_baseSet, twistCore_indexAt,
      twistSumCore_trivializationAt_baseSet, twistSumCore_indexAt] using hx
  have hT : x ∈ (trivializationAt (ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜)
      (fun y ↦ (twistSumCore k).Fiber y ⊗[𝕜] (twistCore m).Fiber y) x₀).baseSet := by
    rw [tensorProduct_trivializationAt_baseSet]
    exact ⟨hS, hL⟩
  ext u v i
  rw [ContinuousLinearMap.inCoordinates_eq hT hx]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.coe_continuousLinearEquivAt_eq,
    Trivialization.symmL_apply _ hT]
  rw [tensorProduct_trivializationAt_symm_apply_tmul hS hL,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) (e := _) hx]
  refine (congrFun (trivializationAt_twistSumTensorEquiv_tmul k m hx
    ((trivializationAt (ι → 𝕜) (twistSumCore k).Fiber x₀).symm x u)
    ((trivializationAt 𝕜 (twistCore m).Fiber x₀).symm x v)) i).trans ?_
  rw [Trivialization.apply_mk_symm _ hS, Trivialization.apply_mk_symm _ hL]
  exact congrFun (ProjectiveTensor.rid_tmul u v).symm i

/-- The fibre equivalences form an analytic section of the Hom bundle. -/
theorem contMDiff_twistSumTensorEquiv :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜)
      (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜 →L[𝕜] (ι → 𝕜))) ω
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦
        TotalSpace.mk' (ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜 →L[𝕜] (ι → 𝕜))
          (E := fun y ↦ ((twistSumCore k).Fiber y ⊗[𝕜] (twistCore m).Fiber y) →L[𝕜]
            (twistSumCore (fun i ↦ k i + m)).Fiber y)
          x (twistSumTensorEquiv k m x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ (ProjectiveTensor.rid 𝕜 (ι → 𝕜)).toContinuousLinearEquiv.toContinuousLinearMap)
    fun _ _ _ hx ↦ inCoordinates_twistSumTensorEquiv k m hx

/-- Tensoring a split bundle on projective space by the line of degree `m` adds `m` to each
summand degree, by an analytic diffeomorphism covering the identity. -/
def twistSumTensorDiffeomorph :
    TotalSpace (ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜)
        (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ (twistSumCore k).Fiber x ⊗[𝕜] (twistCore m).Fiber x)
      ≃ₘ^ω⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜),
        𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ι → 𝕜)⟯
      TotalSpace (ι → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) (fun i ↦ k i + m)).Fiber :=
  bundleDiffeomorphOfHom (twistSumTensorEquiv k m)
    (contMDiff_twistSumTensorEquiv k m)

@[simp] theorem twistSumTensorDiffeomorph_apply
    (p : TotalSpace (ProjectiveTensor 𝕜 (ι → 𝕜) 𝕜)
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ (twistSumCore k).Fiber x ⊗[𝕜] (twistCore m).Fiber x)) :
    twistSumTensorDiffeomorph (𝕜 := 𝕜) (n := n) k m p =
      ⟨p.proj, twistSumTensorEquiv k m p.proj p.snd⟩ :=
  bundleDiffeomorphOfHom_apply _ _ p

@[simp] theorem twistSumTensorDiffeomorph_symm_apply
    (p : TotalSpace (ι → 𝕜) (twistSumCore (𝕜 := 𝕜) (n := n) (fun i ↦ k i + m)).Fiber) :
    (twistSumTensorDiffeomorph (𝕜 := 𝕜) (n := n) k m).symm p =
      ⟨p.proj, (twistSumTensorEquiv k m p.proj).symm p.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply _ _ p

end Projectivization
