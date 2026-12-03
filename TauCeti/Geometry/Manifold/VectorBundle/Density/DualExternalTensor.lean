/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density.Prod
public import TauCeti.Analysis.Normed.Module.TensorProduct.DualDistrib
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Dual densities of an external tensor product

Let `V → M` and `W → N` be finite-rank smooth real vector bundles. Write `|Λ|_M`, `|Λ|_N` and
`|Λ|_{M × N}` for the density lines (`TauCeti.DensityBundle`). This file constructs, over
`M × N`, the smooth isomorphism of vector bundles

`Hom(V, |Λ|_M) ⊠ W ≅ Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})`

(`TauCeti.DensityBundle.dualExternalTensorEquiv`), which sends `φ ⊗ w`, for `φ : V x → |Λ|_M x`
and `w ∈ W y`, to the map `v ⊗ ℓ ↦ φ v ⊗ ℓ w`, the product of densities
`TauCeti.DensityBundle.externalTensorEquiv` of `φ v ∈ |Λ|_M x` and `ℓ w ∈ |Λ|_N y`
(`TauCeti.DensityBundle.dualExternalTensorEquiv_tmul_tmul`).

The bundle on the right is the bundle of `V ⊠ Hom(W, |Λ|_N)`-dual densities on `M × N`: its tests
are what the distributional sections of `V ⊠ Hom(W, |Λ|_N)` act on. The bundle on the left is the
one whose tests are paired with the Schwartz kernels of operators from the sections of `W` to the
distributional sections of `V`. So this isomorphism identifies such a kernel with a distributional
section of `V ⊠ (W* ⊗ |Λ|_N)`, as in Hörmander, §6.3.

In the preferred frames at a point `p₀`, the isomorphism is the constant map
`c • TauCeti.ProjectiveTensor.dualDistribEquiv`, where `c` is the constant
`TauCeti.DensityBundle.prodFrameConstant` of the product of densities
(`TauCeti.DensityBundle.dualExternalTensorEquiv_inFrame`). Hence it is bijective on each fibre,
and it and its inverse are smooth maps of total spaces
(`TauCeti.DensityBundle.contMDiff_dualExternalTensorEquiv`,
`TauCeti.DensityBundle.contMDiff_dualExternalTensorEquiv_symm`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles and their kernels).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]

variable (I J V W) in
/-- The bundle `V ⊠ Hom(W, |Λ|_N)` over `M × N`, the coefficient bundle of the distributional
kernels of operators from the sections of `W` to the distributional sections of `V`. -/
abbrev KernelCoeff : M × N → Type _ :=
  ExternalTensor ℝ V fun y ↦ W y →L[ℝ] DensityBundle J N y

/-- The map `v ⊗ ℓ ↦ φ v ⊗ ℓ w` on the fibre of `V ⊠ Hom(W, |Λ|_N)` over `p`, for
`φ : V p.1 → |Λ|_M p.1` and `w ∈ W p.2`, with values in the densities `|Λ|_{M × N} p`. -/
private def dualExternalTensorPairing {p : M × N} (φ : V p.1 →L[ℝ] DensityBundle I M p.1)
    (w : W p.2) :
    KernelCoeff J V W p →L[ℝ] DensityBundle (I.prod J) (M × N) p where
  toLinearMap := (externalTensorEquiv p).toLinearMap ∘ₗ
    TensorProduct.map φ.toLinearMap
      (LinearMap.applyₗ (R := ℝ) w ∘ₗ ContinuousLinearMap.coeLM ℝ)
  cont := IsModuleTopology.continuous_of_linearMap _

@[simp]
private theorem dualExternalTensorPairing_tmul {p : M × N} (φ : V p.1 →L[ℝ] DensityBundle I M p.1)
    (w : W p.2) (v : V p.1) (ℓ : W p.2 →L[ℝ] DensityBundle J N p.2) :
    dualExternalTensorPairing φ w (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p) =
      externalTensorEquiv p (φ v ⊗ₜ[ℝ] ℓ w) :=
  (rfl)

omit [FiniteDimensional ℝ E'] [∀ x, TopologicalSpace (V x)] in
/-- Continuous linear maps on a fibre of `V ⊠ Hom(W, |Λ|_N)` agree once they agree on pure
tensors. -/
private theorem ext_kernelCoeff {p : M × N} {A : Type*} [AddCommGroup A] [Module ℝ A]
    [TopologicalSpace A] {f g : KernelCoeff J V W p →L[ℝ] A}
    (h : ∀ (v : V p.1) (ℓ : W p.2 →L[ℝ] DensityBundle J N p.2),
      f (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p) = g (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p)) : f = g :=
  ContinuousLinearMap.coe_injective (TensorProduct.ext' h)

variable (I J V W) in
/-- The pairing `(φ, w) ↦ (v ⊗ ℓ ↦ φ v ⊗ ℓ w)` as a bilinear map. -/
private def dualExternalTensorPairingₗ (p : M × N) :
    (V p.1 →L[ℝ] DensityBundle I M p.1) →ₗ[ℝ] W p.2 →ₗ[ℝ]
      (KernelCoeff J V W p →L[ℝ] DensityBundle (I.prod J) (M × N) p) :=
  LinearMap.mk₂ ℝ dualExternalTensorPairing
    (fun φ φ' w ↦ ext_kernelCoeff fun v ℓ ↦ by
      simp [ExternalTensor.add_tmul])
    (fun a φ w ↦ ext_kernelCoeff fun v ℓ ↦ by
      simp [← ExternalTensor.smul_tmul'])
    (fun φ w w' ↦ ext_kernelCoeff fun v ℓ ↦ by
      simp [ExternalTensor.tmul_add])
    (fun a φ w ↦ ext_kernelCoeff fun v ℓ ↦ by
      simp)

variable (I J V W) in
/-- The fibre over `p` of the identification
`Hom(V, |Λ|_M) ⊠ W ≅ Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})`, as a linear map: `φ ⊗ w` goes to
`v ⊗ ℓ ↦ φ v ⊗ ℓ w`. -/
private def dualExternalTensorMap (p : M × N) :
    ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W p →ₗ[ℝ]
      (KernelCoeff J V W p →L[ℝ] DensityBundle (I.prod J) (M × N) p) :=
  TensorProduct.lift (dualExternalTensorPairingₗ I J V W p)

private theorem dualExternalTensorMap_tmul_tmul {p : M × N} (φ : V p.1 →L[ℝ] DensityBundle I M p.1)
    (w : W p.2) (v : V p.1) (ℓ : W p.2 →L[ℝ] DensityBundle J N p.2) :
    dualExternalTensorMap I J V W p
        (φ ⊗ₜ[ℝ] w : ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W p)
        (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p) =
      externalTensorEquiv p (φ v ⊗ₜ[ℝ] ℓ w) :=
  (rfl)

/-! ### The identification in frames -/

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- The norm of `ProjectiveTensor ℝ F (G →L[ℝ] ℝ)`, as a local instance. Instance search does not
find it while it builds the bundle `Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})`: there it must match the
module structure of `ℝ` over itself in `G →L[ℝ] ℝ` against that of a normed space, which needs
unfolding. -/
local instance : NormedAddCommGroup (ProjectiveTensor ℝ F (G →L[ℝ] ℝ)) := inferInstance

local notation "PS" => ProjectiveTensor ℝ (F →L[ℝ] ℝ) G
local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "SrcB" => ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W
local notation "TgtB" =>
  fun q : M × N ↦ KernelCoeff J V W q →L[ℝ] DensityBundle (I.prod J) (M × N) q

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- In the preferred frames at `p₀`, the product of densities `a ⊗ b` reads as `c` times the
product of the readings of `a` and `b`. -/
private theorem externalTensorEquiv_tmul_inFrame {p₀ p : M × N}
    (hp : p ∈ (trivializationAt ℝ (DensityBundle (I.prod J) (M × N)) p₀).baseSet)
    (h₁ : p.1 ∈ (trivializationAt ℝ (DensityBundle I M) p₀.1).baseSet)
    (h₂ : p.2 ∈ (trivializationAt ℝ (DensityBundle J N) p₀.2).baseSet)
    (a : DensityBundle I M p.1) (b : DensityBundle J N p.2) :
    (trivializationAt ℝ (DensityBundle (I.prod J) (M × N)) p₀
        ⟨p, externalTensorEquiv p (a ⊗ₜ[ℝ] b)⟩).2 =
      prodFrameConstant E E' * ((trivializationAt ℝ (DensityBundle I M) p₀.1 ⟨p.1, a⟩).2 *
        (trivializationAt ℝ (DensityBundle J N) p₀.2 ⟨p.2, b⟩).2) := by
  rw [externalTensorEquiv_inFrame
      ((DensityBundle.baseSet_trivializationAt (I := I.prod J) p₀) ▸ hp),
    ExternalTensor.trivializationAt_eq, Trivialization.externalTensor_apply_mk_tmul ⟨h₁, h₂⟩,
    ProjectiveTensor.lid_tmul, smul_eq_mul]

omit [FiniteDimensional ℝ G] in
/-- Evaluating at `w` the `W`-dual density with reading `ℓ` in the preferred frames at `y₀` gives
the density with reading `ℓ` applied to the reading of `w`. -/
private theorem symm_apply_inFrame {y₀ y : N}
    (hW : y ∈ (trivializationAt G W y₀).baseSet)
    (hL : y ∈ (trivializationAt ℝ (DensityBundle J N) y₀).baseSet) (ℓ : G →L[ℝ] ℝ) (w : W y) :
    (trivializationAt ℝ (DensityBundle J N) y₀ ⟨y, (trivializationAt (G →L[ℝ] ℝ)
        (fun y ↦ W y →L[ℝ] DensityBundle J N y) y₀).symm y ℓ w⟩).2 =
      ℓ (trivializationAt G W y₀ ⟨y, w⟩).2 := by
  -- `ℓ` is the reading of `(trivializationAt _ _ y₀).symm y ℓ` in the frames at `y₀`.
  have hX : (trivializationAt (G →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) y₀
      ⟨y, (trivializationAt (G →L[ℝ] ℝ)
        (fun y ↦ W y →L[ℝ] DensityBundle J N y) y₀).symm y ℓ⟩).2 = ℓ := by
    rw [Trivialization.apply_mk_symm _ (by rw [hom_trivializationAt_baseSet]; exact ⟨hW, hL⟩)]
  rw [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates_eq hW hL] at hX
  conv_rhs => rw [← hX]
  simp [hW]

/-- The preferred frames at `p₀` read `φ ⊗ w` in `Hom(V, |Λ|_M) ⊠ W` as the pure tensor of the
readings of `φ` and `w`. -/
private theorem trivializationAt_src_tmul {p₀ p : M × N}
    (h₁ : p.1 ∈ (trivializationAt F V p₀.1).baseSet ∩
      (trivializationAt ℝ (DensityBundle I M) p₀.1).baseSet)
    (h₂ : p.2 ∈ (trivializationAt G W p₀.2).baseSet) (φ : V p.1 →L[ℝ] DensityBundle I M p.1)
    (w : W p.2) :
    (trivializationAt PS SrcB p₀ ⟨p, (φ ⊗ₜ[ℝ] w : SrcB p)⟩).2 =
      ProjectiveTensor.mk ((trivializationAt (F →L[ℝ] ℝ)
        (fun x ↦ V x →L[ℝ] DensityBundle I M x) p₀.1 ⟨p.1, φ⟩).2 ⊗ₜ[ℝ]
          (trivializationAt G W p₀.2 ⟨p.2, w⟩).2) := by
  rw [ExternalTensor.trivializationAt_eq, Trivialization.externalTensor_apply_mk_tmul
    ⟨by rw [hom_trivializationAt_baseSet]; exact h₁, h₂⟩]

/-- The inverse of the preferred frames at `p₀` of `V ⊠ Hom(W, |Λ|_N)` sends the pure tensor
`f ⊗ ℓ` of model vectors to the pure tensor of their inverse readings. -/
private theorem continuousLinearEquivAt_symm_kernelCoeff {p₀ p : M × N}
    (hK : p ∈ (trivializationAt PK (KernelCoeff J V W) p₀).baseSet)
    (h₁ : p.1 ∈ (trivializationAt F V p₀.1).baseSet)
    (h₂ : p.2 ∈ (trivializationAt G W p₀.2).baseSet ∩
      (trivializationAt ℝ (DensityBundle J N) p₀.2).baseSet) (f : F) (ℓ : G →L[ℝ] ℝ) :
    ((trivializationAt PK (KernelCoeff J V W) p₀).continuousLinearEquivAt ℝ p hK).symm
        (ProjectiveTensor.mk (f ⊗ₜ[ℝ] ℓ)) =
      ((trivializationAt F V p₀.1).symm p.1 f ⊗ₜ[ℝ]
        (trivializationAt (G →L[ℝ] ℝ) (fun y ↦ W y →L[ℝ] DensityBundle J N y) p₀.2).symm p.2 ℓ :
          KernelCoeff J V W p) := by
  rw [Trivialization.continuousLinearEquivAt_symm_apply, ExternalTensor.trivializationAt_eq,
    Trivialization.externalTensor_symm_apply_tmul
      ⟨h₁, by rw [hom_trivializationAt_baseSet]; exact h₂⟩]

/-- The fibre maps in the preferred frames at `p₀`: the constant map
`c • TauCeti.ProjectiveTensor.dualDistribEquiv`. -/
private theorem dualExternalTensorMap_inFrame {p₀ p : M × N}
    (hp : p ∈ (trivializationAt PS SrcB p₀).baseSet ∩
      (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀).baseSet)
    (u : SrcB p) :
    (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀ ⟨p, dualExternalTensorMap I J V W p u⟩).2 =
      (prodFrameConstant E E' • (ProjectiveTensor.dualDistribEquiv ℝ F G :
        PS →L[ℝ] (PK →L[ℝ] ℝ))) (trivializationAt PS SrcB p₀ ⟨p, u⟩).2 := by
  obtain ⟨hs, ht⟩ := hp
  have h₁ := hs
  have h₂ := ht
  rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor,
    hom_trivializationAt_baseSet] at h₁
  rw [hom_trivializationAt_baseSet, ExternalTensor.trivializationAt_eq,
    Trivialization.baseSet_externalTensor, hom_trivializationAt_baseSet] at h₂
  have hK : p ∈ (trivializationAt PK (KernelCoeff J V W) p₀).baseSet := by
    rw [ExternalTensor.trivializationAt_eq, Trivialization.baseSet_externalTensor,
      hom_trivializationAt_baseSet]
    exact h₂.1
  -- Both sides are linear in `u`, so it suffices to compare them on pure tensors `φ ⊗ w`.
  suffices H : (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀).linearMapAt ℝ p ∘ₗ
      dualExternalTensorMap I J V W p =
      (prodFrameConstant E E' • (ProjectiveTensor.dualDistribEquiv ℝ F G :
        PS →L[ℝ] (PK →L[ℝ] ℝ))).toLinearMap ∘ₗ (trivializationAt PS SrcB p₀).linearMapAt ℝ p by
    simpa [Trivialization.coe_linearMapAt_of_mem _ hs, Trivialization.coe_linearMapAt_of_mem _ ht]
      using LinearMap.congr_fun H u
  refine TensorProduct.ext' fun (φ : V p.1 →L[ℝ] DensityBundle I M p.1) (w : W p.2) ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Trivialization.coe_linearMapAt_of_mem _ hs,
    Trivialization.coe_linearMapAt_of_mem _ ht, ContinuousLinearMap.coe_coe]
  rw [trivializationAt_src_tmul h₁.1 h₁.2, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates_eq hK h₂.2]
  refine ProjectiveTensor.continuousLinearMap_ext fun f' ℓ' ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    continuousLinearEquivAt_symm_kernelCoeff hK h₂.1.1 h₂.1.2,
    dualExternalTensorMap_tmul_tmul, smul_apply,
    ProjectiveTensor.dualDistribEquiv_tmul_tmul]
  -- The density factor is `c` times the product of the readings of the two densities.
  refine (externalTensorEquiv_tmul_inFrame h₂.2 h₁.1.2 h₂.1.2.2 _ _).trans ?_
  rw [smul_eq_mul, symm_apply_inFrame h₂.1.2.1 h₂.1.2.2, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates_eq h₁.1.1 h₁.1.2]
  simp

include F G in
/-- The fibre maps `dualExternalTensorMap` are bijective: in the preferred
frames at `p` they read as the isomorphism `c • TauCeti.ProjectiveTensor.dualDistribEquiv`. -/
private theorem bijective_dualExternalTensorMap (p : M × N) :
    Function.Bijective (dualExternalTensorMap I J V W p) := by
  have hs := mem_baseSet_trivializationAt PS SrcB p
  have ht := mem_baseSet_trivializationAt (PK →L[ℝ] ℝ) TgtB p
  have h := dualExternalTensorMap_inFrame (I := I) (J := J) (V := V) (W := W) ⟨hs, ht⟩
  have hc := prodFrameConstant_ne_zero (E := E) (E' := E')
  refine ⟨fun u u' huu' ↦ ?_, fun T ↦ ?_⟩
  · -- Equal images have equal readings, so `u` and `u'` have equal readings.
    have := (h u).symm.trans ((congrArg (fun T ↦ (trivializationAt (PK →L[ℝ] ℝ) TgtB p ⟨p, T⟩).2)
      huu').trans (h u'))
    rw [smul_apply, smul_apply, smul_right_inj hc,
      ContinuousLinearEquiv.coe_coe, (ProjectiveTensor.dualDistribEquiv ℝ F G).injective.eq_iff]
      at this
    rw [← (trivializationAt PS SrcB p).symm_apply_apply_mk hs u, this,
      (trivializationAt PS SrcB p).symm_apply_apply_mk hs u']
  · -- The preimage of `T` is read in the frames at `p` through the inverse of the reading.
    refine ⟨(trivializationAt PS SrcB p).symm p ((ProjectiveTensor.dualDistribEquiv ℝ F G).symm
      ((prodFrameConstant E E')⁻¹ • (trivializationAt (PK →L[ℝ] ℝ) TgtB p ⟨p, T⟩).2)), ?_⟩
    conv_lhs => rw [← (trivializationAt (PK →L[ℝ] ℝ) TgtB p).symm_apply_apply_mk ht
      (dualExternalTensorMap I J V W p _), h]
    rw [(trivializationAt PS SrcB p).apply_mk_symm hs, smul_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ hc,
      (trivializationAt (PK →L[ℝ] ℝ) TgtB p).symm_apply_apply_mk ht]

variable (I J F G V W) in
/-- The identification `Hom(V, |Λ|_M) ⊠ W ≅ Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})` over `p`:
`φ ⊗ w` goes to `v ⊗ ℓ ↦ φ v ⊗ ℓ w` (`TauCeti.DensityBundle.dualExternalTensorEquiv_tmul_tmul`),
where `φ v ⊗ ℓ w` is the product of the densities `φ v` on `M` and `ℓ w` on `N`. -/
def dualExternalTensorEquiv (p : M × N) : SrcB p ≃ₗ[ℝ] TgtB p :=
  LinearEquiv.ofBijective (dualExternalTensorMap I J V W p)
    (bijective_dualExternalTensorMap (F := F) (G := G) p)

@[simp]
theorem dualExternalTensorEquiv_tmul_tmul {p : M × N} (φ : V p.1 →L[ℝ] DensityBundle I M p.1)
    (w : W p.2) (v : V p.1) (ℓ : W p.2 →L[ℝ] DensityBundle J N p.2) :
    dualExternalTensorEquiv I J F V G W p (φ ⊗ₜ[ℝ] w : SrcB p) (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p) =
      externalTensorEquiv p (φ v ⊗ₜ[ℝ] ℓ w) :=
  dualExternalTensorMap_tmul_tmul φ w v ℓ

/-- **The identification in frames.** In the preferred frames at `p₀`, the identification
`Hom(V, |Λ|_M) ⊠ W ≅ Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})` is the constant map
`c • TauCeti.ProjectiveTensor.dualDistribEquiv`, with `c = prodFrameConstant E E'`. -/
theorem dualExternalTensorEquiv_inFrame {p₀ p : M × N}
    (hp : p ∈ (trivializationAt PS SrcB p₀).baseSet ∩
      (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀).baseSet)
    (u : SrcB p) :
    (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀ ⟨p, dualExternalTensorEquiv I J F V G W p u⟩).2 =
      (prodFrameConstant E E' • (ProjectiveTensor.dualDistribEquiv ℝ F G :
        PS →L[ℝ] (PK →L[ℝ] ℝ))) (trivializationAt PS SrcB p₀ ⟨p, u⟩).2 :=
  dualExternalTensorMap_inFrame hp u

/-- **The inverse identification in frames.** In the preferred frames at `p₀`, the inverse of
`TauCeti.DensityBundle.dualExternalTensorEquiv` is the constant map
`c⁻¹ • (TauCeti.ProjectiveTensor.dualDistribEquiv)⁻¹`. -/
theorem dualExternalTensorEquiv_symm_inFrame {p₀ p : M × N}
    (hp : p ∈ (trivializationAt PS SrcB p₀).baseSet ∩
      (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀).baseSet)
    (T : TgtB p) :
    (trivializationAt PS SrcB p₀ ⟨p, (dualExternalTensorEquiv I J F V G W p).symm T⟩).2 =
      ((prodFrameConstant E E')⁻¹ • ((ProjectiveTensor.dualDistribEquiv ℝ F G).symm :
        (PK →L[ℝ] ℝ) →L[ℝ] PS)) (trivializationAt (PK →L[ℝ] ℝ) TgtB p₀ ⟨p, T⟩).2 := by
  have h := dualExternalTensorEquiv_inFrame hp ((dualExternalTensorEquiv I J F V G W p).symm T)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, smul_apply, smul_apply, map_smul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, inv_smul_smul₀ prodFrameConstant_ne_zero]

variable {n : WithTop ℕ∞}

/-- **The identification is smooth.** `TauCeti.DensityBundle.dualExternalTensorEquiv` is a smooth
map of total spaces. -/
theorem contMDiff_dualExternalTensorEquiv :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, PS)) ((I.prod J).prod 𝓘(ℝ, PK →L[ℝ] ℝ)) n
      (fun q : TotalSpace PS SrcB ↦ TotalSpace.mk' (PK →L[ℝ] ℝ) (E := TgtB) q.proj
        (dualExternalTensorEquiv I J F V G W q.proj q.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun p ↦ dualExternalTensorEquiv I J F V G W p)
    (prodFrameConstant E E' • (ProjectiveTensor.dualDistribEquiv ℝ F G :
      PS →L[ℝ] (PK →L[ℝ] ℝ))) fun _ _ hp u ↦ dualExternalTensorEquiv_inFrame hp u

/-- **The inverse identification is smooth.** The inverse of
`TauCeti.DensityBundle.dualExternalTensorEquiv` is a smooth map of total spaces. -/
theorem contMDiff_dualExternalTensorEquiv_symm :
    ContMDiff ((I.prod J).prod 𝓘(ℝ, PK →L[ℝ] ℝ)) ((I.prod J).prod 𝓘(ℝ, PS)) n
      (fun q : TotalSpace (PK →L[ℝ] ℝ) TgtB ↦ TotalSpace.mk' PS (E := SrcB) q.proj
        ((dualExternalTensorEquiv I J F V G W q.proj).symm q.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun p ↦ (dualExternalTensorEquiv I J F V G W p).symm)
    ((prodFrameConstant E E')⁻¹ • ((ProjectiveTensor.dualDistribEquiv ℝ F G).symm :
      (PK →L[ℝ] ℝ) →L[ℝ] PS)) fun _ _ hp T ↦ dualExternalTensorEquiv_symm_inFrame ⟨hp.2, hp.1⟩ T

end TauCeti.DensityBundle
