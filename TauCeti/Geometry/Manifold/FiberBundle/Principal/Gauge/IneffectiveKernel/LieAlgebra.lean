/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
import TauCeti.Geometry.Lie.Exponential.LocallyConstant
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# The Lie algebra of the ineffective kernel of the gauge action

Let `P → B` be a smooth principal `G`-bundle with Lie algebra `𝔤` and centre `𝔷 ⊆ 𝔤`. The
sections of the adjoint bundle `ad P` are the tensorial zero-forms, the maps `ξ : P → 𝔤` with
`ξ(x · g) = Ad(g⁻¹) ξ(x)` (`TauCeti.PrincipalBundle.IsAdTensorialForm`), and each generates the
one-parameter group of gauge functions `x ↦ exp(t ξ(x))`
(`TauCeti.PrincipalBundle.mulInvariantExp_mem_gaugeGroup`). This file computes which of them lie
in the ineffective kernel `I_P` of the gauge action on connections
(`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`): the Lie algebra of `I_P` is the space
`H⁰(𝔷_P)` of parallel sections of the flat bundle `𝔷_P = P ×_Ad 𝔷`.

* **Locally constant sections are central.** The derivative of a tensorial zero-form along the
  fundamental vector field of `ζ` is `dξ(ζ♯) = -[ζ, ξ]`
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`). If `ξ`
  is locally constant this vanishes for every `ζ`, and `ξ(x) ∈ 𝔷`
  (`TauCeti.PrincipalBundle.IsAdTensorialForm.mem_center_of_isLocallyConstant`).
* **They are the parallel sections of `𝔷_P`.** For a `𝔷`-valued `ξ` and any `𝔤`-valued
  one-form `A`, the covariant derivative is `d_A ξ = dξ + [A, ξ] = dξ`
  (`TauCeti.PrincipalBundle.gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center`). So a tensorial
  zero-form is locally constant exactly when it takes values in `𝔷` and is parallel for a
  connection `A`, `d_A ξ = 0`, and then it is parallel for every connection
  (`isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle.IsAdTensorialForm`).
* **The Lie algebra of the ineffective kernel.** Over a Hausdorff σ-compact finite-dimensional
  base of positive dimension, `I_P` consists of the locally constant gauge functions
  (`TauCeti.PrincipalBundle.mem_gaugeIneffectiveKernel_iff_isLocallyConstant`). The exponential
  lines `t ↦ exp(t ξ(x))` determine `ξ(x)`, so `x ↦ exp(t ξ(x))` is locally constant for every `t`
  exactly when `ξ` is (`forall_isLocallyConstant_mulInvariantExp_smul_iff`). Hence `exp(t ξ)`
  lies in `I_P` for every `t` exactly when `ξ` is locally constant
  (`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant`, in the
  namespace `TauCeti.PrincipalBundle`), that is, when `ξ ∈ H⁰(𝔷_P)`
  (`TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`).

**Evaluation at a point.** Let `S ⊆ G` be the component stabilizer of a point `x₀` of the total
space (`TauCeti.componentStabilizer`), so that evaluation at `x₀` identifies `I_P` with the
centralizer `C_G(S)` (`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`). On Lie
algebras, evaluation at `x₀` identifies `H⁰(𝔷_P)` with the vectors of `𝔤` fixed by `Ad(S)`, the
Lie algebra of `C_G(S)`:

* the value at `x₀` of a locally constant tensorial zero-form is fixed by `Ad(s)` for `s ∈ S`,
  since `x₀ · s` lies in the component of `x₀`
  (`adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant`, in the namespace
  `TauCeti.PrincipalBundle.IsAdTensorialForm`);
* over a preconnected base, every point `y` has a right translate `y · a` in the component of
  `x₀`, so a locally constant tensorial zero-form is `ξ(y) = Ad(a) ξ(x₀)` and is determined by its
  value at `x₀` (`TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_isLocallyConstant_of_apply_eq`);
* conversely, for `X` fixed by `Ad(S)` the formula `ξ(y) = Ad(a) X` defines a locally constant
  tensorial zero-form with `ξ(x₀) = X`
  (`TauCeti.PrincipalBundle.exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff`).

For a connected total space `S = G` and `H⁰(𝔷_P)` is the `Ad(G)`-fixed part of `𝔷`; for the
trivial bundle over a connected base `S = G⁰` and it is all of `𝔷`.

## Main results

* `TauCeti.PrincipalBundle.IsAdTensorialForm.mem_center_of_isLocallyConstant`: locally constant
  sections of the adjoint bundle take values in the centre of the Lie algebra.
* `TauCeti.PrincipalBundle.gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center`: the covariant
  derivative of a central section is its exterior derivative.
* `isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle.IsAdTensorialForm`: they are the central sections parallel for a
  connection.
* `TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`:
  `Lie(I_P) = H⁰(𝔷_P)`.
* `TauCeti.PrincipalBundle.exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff` and
  `TauCeti.PrincipalBundle.IsAdTensorialForm.eq_of_isLocallyConstant_of_apply_eq`: evaluation at
  `x₀` identifies `H⁰(𝔷_P)` with the vectors fixed by the adjoint action of the component
  stabilizer.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces I*, Duke Math. J.
  80 (1995), 737–756, §1 (the subgroup of the gauge group acting trivially on connections).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras `H⁰`).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [FiniteDimensional ℝ EG] [IG.Boundaryless]
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0}

variable {β : EG →L[ℝ] EG →L[ℝ] EG}

omit [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] [IG.Boundaryless] in
/-- **The covariant derivative of a central section is its exterior derivative**: for a zero-form
`ξ` with values in the centre `𝔷` of the Lie algebra and any `𝔤`-valued one-form `A`, the bracket
term of `d_A ξ = dξ + [A, ξ]` vanishes. -/
theorem gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hz : ∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G))
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (gaugeCovariantDeriv β A ξ).val = mextDeriv ξ.val := by
  refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have h : β (A.val x v) (ξ.val x 0) = 0 := (hβ _ _).trans ((LieModule.mem_maxTrivSubmodule ℝ
    (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) _).1 (hz x) _)
  rw [gaugeCovariantDeriv_val, h, add_zero]

namespace IsAdTensorialForm

/-- **Locally constant sections of the adjoint bundle are the parallel sections of `𝔷_P`.** For
any `𝔤`-valued one-form `A`, for instance a connection form, a tensorial zero-form `ξ` is locally
constant exactly when it takes values in the centre `𝔷` of the Lie algebra and is parallel,
`d_A ξ = dξ + [A, ξ] = 0`: on `𝔷`-valued forms the bracket term vanishes. A locally constant `ξ` is
central because its derivative `dξ(ζ♯) = -[ζ, ξ]` along the fundamental vector field of `ζ`
(`TauCeti.PrincipalBundle.IsAdTensorialForm.mextDeriv_apply_rightFundamentalVectorField`)
vanishes. -/
theorem isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hξ : IsAdTensorialForm ξ)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (IsLocallyConstant fun x ↦ ξ.val x 0) ↔
      (∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) ∧
        gaugeCovariantDeriv β A ξ = 0 := by
  -- `ξ` is locally constant exactly when `dξ = 0`.
  have hd : (IsLocallyConstant fun x ↦ ξ.val x 0) ↔ mextDeriv ξ.val = 0 := by
    conv_rhs => rw [SmoothForm.eq_ofFunction ξ, SmoothForm.coe_ofFunction]
    exact (mextDeriv_ofFunction_eq_zero_iff
      (ξ.contMDiff_apply_zero.mdifferentiable (by simp))).symm
  refine ⟨fun hc ↦ ?_, fun ⟨hz, hA⟩ ↦ hd.2 ?_⟩
  · -- `-[ζ, ξ(x)] = dξ(ζ♯) = 0`.
    have hz (x : ManifoldTotalSpace G P) : ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) :=
      (LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G) (GroupLieAlgebra IG G) _).2
        fun ζ ↦ by
          have h := hξ.mextDeriv_apply_rightFundamentalVectorField hβ x ζ
          rw [hd.1 hc] at h
          exact (hβ ζ _).symm.trans (neg_eq_zero.1 h.symm)
    refine ⟨hz, Subtype.ext ?_⟩
    rw [gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center hβ hz, hd.1 hc, ZeroMemClass.coe_zero]
  · rw [← gaugeCovariantDeriv_val_eq_mextDeriv_of_mem_center hβ hz A, hA, ZeroMemClass.coe_zero]

/-- **Locally constant sections of the adjoint bundle are central.** A locally constant tensorial
zero-form `ξ`, an equivariant map `ξ : P → 𝔤`, takes its values in the centre `𝔷` of the Lie
algebra: its derivative `dξ(ζ♯) = -[ζ, ξ]` along the fundamental vector field of `ζ` vanishes. -/
theorem mem_center_of_isLocallyConstant (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0) (x : ManifoldTotalSpace G P) :
    ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  -- The bracket of the Lie algebra as a continuous bilinear map.
  let β : EG →L[ℝ] EG →L[ℝ] EG := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (LieAlgebra.ad ℝ (GroupLieAlgebra IG G) :
        GroupLieAlgebra IG G →ₗ[ℝ] Module.End ℝ (GroupLieAlgebra IG G)))
  have hβ (a b : GroupLieAlgebra IG G) : β a b = ⁅a, b⁆ := LieAlgebra.ad_apply ℝ _ a b
  exact ((isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero hβ hξ 0).1
    hc).1 x

/-- **Locally constant sections of the adjoint bundle are parallel for every connection**:
`d_A ξ = 0` for every `𝔤`-valued one-form `A`. -/
theorem gaugeCovariantDeriv_eq_zero_of_isLocallyConstant
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0)
    (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    gaugeCovariantDeriv β A ξ = 0 :=
  ((isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero hβ hξ A).1 hc).2

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- **The value at a point of a locally constant section is fixed by the component stabilizer**:
if `x · s` lies in the connected component of `x`, then `Ad(s⁻¹) ξ(x) = ξ(x · s) = ξ(x)`, so
`Ad(s) ξ(x) = ξ(x)`. -/
theorem adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant [ContinuousMul G]
    (hξ : IsAdTensorialForm ξ) (hc : IsLocallyConstant fun x ↦ ξ.val x 0)
    {x : ManifoldTotalSpace G P} {s : G} (hs : s ∈ componentStabilizer G x) :
    Lie.adjointContinuousLinearMap (I := IG) s (ξ.val x 0 : GroupLieAlgebra IG G) = ξ.val x 0 := by
  have h := hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (mem_componentStabilizer_iff.1 (inv_mem hs)) mem_connectedComponent
  rw [hξ.apply_op_smul_zero, inv_inv] at h
  exact h

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] [PrincipalBundle G P] in
/-- **A locally constant section is the adjoint translate of its value at `x₀`**: if `y · a` lies
in the connected component of `x₀`, then `ξ(y) = Ad(a) ξ(y · a) = Ad(a) ξ(x₀)`. -/
theorem apply_eq_adjointContinuousLinearMap_apply_of_isLocallyConstant (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0) {x₀ y : ManifoldTotalSpace G P} {a : G}
    (ha : op a • y ∈ connectedComponent x₀) :
    ξ.val y 0 = Lie.adjointContinuousLinearMap (I := IG) a (ξ.val x₀ 0 : GroupLieAlgebra IG G) := by
  have h := hc.apply_eq_of_isPreconnected isPreconnected_connectedComponent ha
    mem_connectedComponent
  rw [hξ.apply_op_smul_zero] at h
  rw [← h]
  exact (Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv a _).symm

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- **A locally constant section is determined by its value at one point**, over a preconnected
base: every point `y` has a right translate `y · a` in the component of `x₀`, and
`ξ(y) = Ad(a) ξ(x₀)`. -/
theorem eq_of_isLocallyConstant_of_apply_eq [PreconnectedSpace B]
    {η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} (hξ : IsAdTensorialForm ξ)
    (hη : IsAdTensorialForm η) (hξc : IsLocallyConstant fun x ↦ ξ.val x 0)
    (hηc : IsLocallyConstant fun x ↦ η.val x 0) {x₀ : ManifoldTotalSpace G P}
    (h : ξ.val x₀ 0 = η.val x₀ 0) : ξ = η := by
  have := continuousMul_of_contMDiffMul IG ∞ (G := G)
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  rw [SmoothForm.eq_ofFunction ξ, SmoothForm.eq_ofFunction η]
  congr 1
  ext y
  obtain ⟨a, ha⟩ := exists_op_smul_mem_connectedComponent x₀ y
  simp only [ContMDiffMap.coeFn_mk]
  rw [hξ.apply_eq_adjointContinuousLinearMap_apply_of_isLocallyConstant hξc ha,
    hη.apply_eq_adjointContinuousLinearMap_apply_of_isLocallyConstant hηc ha, h]

end IsAdTensorialForm

omit [FiniteDimensional ℝ EG] [IG.Boundaryless] in
/-- **The values at `x₀` of the locally constant sections of the adjoint bundle**, over a
preconnected base, are exactly the vectors fixed by the adjoint action of the component stabilizer
`S` of `x₀`, the Lie algebra of the centralizer `C_G(S)`. For such a vector `X`, every point `y` has
a right translate `y · a` in the component of `x₀`, and `ξ(y) = Ad(a) X` does not depend on the
choice of `a`, because two choices differ by an element of `S`. -/
theorem exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff [ContinuousMul G]
    [PreconnectedSpace B] {x₀ : ManifoldTotalSpace G P} {X : GroupLieAlgebra IG G} :
    (∃ ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0, IsAdTensorialForm ξ ∧
      (IsLocallyConstant fun x ↦ ξ.val x 0) ∧ ξ.val x₀ 0 = X) ↔
      ∀ s ∈ componentStabilizer G x₀, Lie.adjointContinuousLinearMap (I := IG) s X = X := by
  refine ⟨fun ⟨ξ, hξ, hc, hX⟩ s hs ↦ hX ▸
    hξ.adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant hc hs, fun hX ↦ ?_⟩
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  -- `Ad(b) X` only depends on `b` up to right multiplication by the component stabilizer.
  obtain ⟨f, hlc, hf⟩ := exists_isLocallyConstant_apply_eq_of_op_smul_mem_connectedComponent
    (α := EG) (F := fun b ↦ Lie.adjointContinuousLinearMap (I := IG) b X) fun b b' hk ↦ by
      conv_lhs => rw [← hX _ hk]
      rw [← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul,
        mul_inv_cancel_left]
  set ξ := SmoothForm.ofFunction (show C^∞⟮IB.prod IG, ManifoldTotalSpace G P; 𝓘(ℝ, EG), EG⟯ from
    ⟨f, hlc.contMDiff⟩)
  have hξ (y : ManifoldTotalSpace G P) (v : Fin 0 → TangentSpace (IB.prod IG) y) :
      ξ.val y v = f y := by
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, ContMDiffMap.coeFn_mk]
  refine ⟨ξ, ⟨fun _ _ i ↦ i.elim0, fun g y v ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_op_smul_mem_connectedComponent x₀ y
    rw [hξ, hξ, hf _ (g⁻¹ * a) (by simpa [smul_smul, ← op_mul] using ha), hf y a ha,
      Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]
  · simpa only [hξ] using hlc
  · rw [hξ, hf x₀ 1 (by simpa using mem_connectedComponent), Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply]

/-! ### The Lie algebra of the ineffective kernel -/

section PositiveDimension

variable [T2Space G] [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- **The one-parameter groups in the ineffective kernel**, over a Hausdorff σ-compact
finite-dimensional base of positive dimension: for a section `ξ` of the adjoint bundle, the gauge
functions `exp(t ξ)` lie in the ineffective kernel for every `t` exactly when `ξ` is locally
constant. -/
theorem forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant
    (hξ : IsAdTensorialForm ξ) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val x 0 : GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ : gaugeGroup G P IB IG) ∈
          gaugeIneffectiveKernel G P IB IG) ↔ IsLocallyConstant fun x ↦ ξ.val x 0 := by
  have := ManifoldTotalSpace.locallyConnectedSpace G P IB IG
  simp only [mem_gaugeIneffectiveKernel_iff_isLocallyConstant]
  exact forall_isLocallyConstant_mulInvariantExp_smul_iff

/-- **The Lie algebra of the ineffective kernel is `H⁰(𝔷_P)`**, over a Hausdorff σ-compact
finite-dimensional base of positive dimension: for a section `ξ` of the adjoint bundle and any
`𝔤`-valued one-form `A`, for instance a connection form, the gauge functions `exp(t ξ)` lie in
the ineffective kernel for every `t` exactly when `ξ` takes values in the centre `𝔷` of the Lie
algebra and is parallel, `d_A ξ = 0`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hξ : IsAdTensorialForm ξ) (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val x 0 : GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ : gaugeGroup G P IB IG) ∈
          gaugeIneffectiveKernel G P IB IG) ↔
      (∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G)) ∧
        gaugeCovariantDeriv β A ξ = 0 :=
  (forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant hξ).trans
    (hξ.isLocallyConstant_iff_forall_mem_center_and_gaugeCovariantDeriv_eq_zero hβ A)

end PositiveDimension

end TauCeti.PrincipalBundle
