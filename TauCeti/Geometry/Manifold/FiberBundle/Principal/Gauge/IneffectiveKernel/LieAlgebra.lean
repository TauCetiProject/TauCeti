/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Exponential.LocallyConstant
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Topology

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

* **Locally constant sections are central.** Along the curve `u ↦ x · exp(u ζ)`, which stays in
  the connected component of `x`, a tensorial zero-form is `Ad(exp(-u ζ)) ξ(x)`. If `ξ` is locally
  constant this is constant, so its velocity `-[ζ, ξ(x)]` at `u = 0` vanishes for every `ζ`, and
  `ξ(x) ∈ 𝔷` (`TauCeti.PrincipalBundle.IsAdTensorialForm.mem_center_of_isLocallyConstant`).
* **They are the parallel sections of `𝔷_P`.** For a `𝔷`-valued `ξ` and any `𝔤`-valued
  one-form `A`, the covariant derivative is `d_A ξ = dξ + [A, ξ] = dξ`. So a tensorial zero-form is
  locally constant exactly when it takes values in `𝔷` and is parallel for a connection `A`,
  `d_A ξ = 0`, and then it is parallel for every connection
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

namespace IsAdTensorialForm

/-- **Locally constant sections of the adjoint bundle are central.** A locally constant tensorial
zero-form `ξ`, an equivariant map `ξ : P → 𝔤`, takes its values in the centre `𝔷` of the Lie
algebra: along the curve `u ↦ x · exp(-u ζ)`, which stays in the component of `x`, it is
`Ad(exp(u ζ)) ξ(x)`, so this is constant in `u` and its velocity `[ζ, ξ(x)]` at `0` vanishes. -/
theorem mem_center_of_isLocallyConstant (hξ : IsAdTensorialForm ξ)
    (hc : IsLocallyConstant fun x ↦ ξ.val x 0) (x : ManifoldTotalSpace G P) :
    ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G) := by
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  refine (LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G) (GroupLieAlgebra IG G)
    _).2 fun ζ ↦ ?_
  set X : GroupLieAlgebra IG G := ξ.val x 0
  -- `Ad(exp(u ζ)) X = ξ(x · exp(-u ζ))` is the value of `ξ` on the component of `x`.
  have hconst (u : ℝ) :
      Lie.tangentAd (I := IG) (mulInvariantExp (I := IG) (G := G) (u • ζ)) X = X := by
    have hγ := (isMIntegralCurve_op_mulInvariantExp_smul (IB := IB) (P := P) (-ζ) x).continuous
    have h : ξ.val (op (mulInvariantExp (I := IG) (u • -ζ)) • x) 0 =
        ξ.val (op (mulInvariantExp (I := IG) ((0 : ℝ) • -ζ)) • x) 0 :=
      hc.apply_eq_of_isPreconnected (isPreconnected_univ.image _ hγ.continuousOn)
        ⟨u, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩
    rw [zero_smul, mulInvariantExp_zero, op_one, one_smul, hξ.apply_op_smul_zero, smul_neg,
      mulInvariantExp_neg, inv_inv] at h
    exact (Lie.tangentAd_apply _ _).trans h
  have hd := Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := IG) (G := G) ζ X
  simp only [hconst] at hd
  exact (LieAlgebra.ad_apply ℝ (GroupLieAlgebra IG G) ζ X).symm.trans
    (hd.unique (hasDerivAt_const (0 : ℝ) (show EG from X)))

variable {β : EG →L[ℝ] EG →L[ℝ] EG}

/-- **Locally constant sections of the adjoint bundle are the parallel sections of `𝔷_P`.** For
any `𝔤`-valued one-form `A`, for instance a connection form, a tensorial zero-form `ξ` is locally
constant exactly when it takes values in the centre `𝔷` of the Lie algebra and is parallel,
`d_A ξ = dξ + [A, ξ] = 0`: on `𝔷`-valued forms the bracket term vanishes. -/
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
  -- On `𝔷`-valued forms the bracket `[A, ξ]` vanishes.
  have hβz (hz : ∀ x, ξ.val x 0 ∈ LieAlgebra.center ℝ (GroupLieAlgebra IG G))
      (x : ManifoldTotalSpace G P) (a : EG) :
      β a (ξ.val x 0) = 0 :=
    (hβ _ _).trans ((LieModule.mem_maxTrivSubmodule ℝ (GroupLieAlgebra IG G)
      (GroupLieAlgebra IG G) _).1 (hz x) _)
  refine ⟨fun hc ↦ ⟨mem_center_of_isLocallyConstant hξ hc, ?_⟩, fun ⟨hz, hA⟩ ↦ hd.2 ?_⟩
  · refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [gaugeCovariantDeriv_val, hd.1 hc, hβz (mem_center_of_isLocallyConstant hξ hc), add_zero,
      ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero, Pi.zero_apply]
  · refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
    have h := congrArg (fun φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 ↦
      φ.val x v) hA
    rwa [gaugeCovariantDeriv_val, hβz hz, add_zero, ZeroMemClass.coe_zero, Pi.zero_apply,
      FunLike.coe_zero, Pi.zero_apply] at h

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
  have : LocallyConnectedSpace (ManifoldTotalSpace G P) :=
    have := (IB.prod IG).locallyPathConnectedSpace_of_chartedSpace (ManifoldTotalSpace G P)
    inferInstance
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
  have : LocallyConnectedSpace (ManifoldTotalSpace G P) :=
    have := (IB.prod IG).locallyPathConnectedSpace_of_chartedSpace (ManifoldTotalSpace G P)
    inferInstance
  choose a ha using fun y ↦ exists_op_smul_mem_connectedComponent x₀ y
  -- The value `Ad(b) X` does not depend on the element `b` carrying `y` into the component of `x₀`.
  have key {y : ManifoldTotalSpace G P} {b : G} (hb : op b • y ∈ connectedComponent x₀) :
      Lie.adjointContinuousLinearMap (I := IG) (a y) X =
        Lie.adjointContinuousLinearMap (I := IG) b X := by
    have hk : (a y)⁻¹ * b ∈ componentStabilizer G x₀ :=
      mem_componentStabilizer_of_mem_connectedComponent (ha y)
        (by simpa [smul_smul, ← op_mul] using hb)
    conv_lhs => rw [← hX _ hk]
    rw [← ContinuousLinearMap.comp_apply, ← Lie.adjointContinuousLinearMap_mul, mul_inv_cancel_left]
  set f : ManifoldTotalSpace G P → EG := fun y ↦ Lie.adjointContinuousLinearMap (I := IG) (a y) X
  have hlc : IsLocallyConstant f :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun y ↦
      Filter.eventually_of_mem ((isOpen_connectedComponent.preimage
        (continuous_const_smul (op (a y)))).mem_nhds (ha y)) fun _ hy ↦ key hy
  set ξ := SmoothForm.ofFunction (show C^∞⟮IB.prod IG, ManifoldTotalSpace G P; 𝓘(ℝ, EG), EG⟯ from
    ⟨f, hlc.contMDiff⟩)
  have hξ (y : ManifoldTotalSpace G P) (v : Fin 0 → TangentSpace (IB.prod IG) y) :
      ξ.val y v = f y := by
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, ContMDiffMap.coeFn_mk]
  refine ⟨ξ, ⟨fun _ _ i ↦ i.elim0, fun g y v ↦ ?_⟩, ?_, ?_⟩
  · rw [hξ, hξ]
    refine (key (y := op g • y) (b := g⁻¹ * a y)
      (by simpa [smul_smul, ← op_mul] using ha y)).trans ?_
    rw [Lie.adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply]
  · simpa only [hξ] using hlc
  · rw [hξ]
    exact (key (y := x₀) (b := 1) (by simpa using mem_connectedComponent)).trans
      (by rw [Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply])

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
  have : LocallyConnectedSpace (ManifoldTotalSpace G P) :=
    have := (IB.prod IG).locallyPathConnectedSpace_of_chartedSpace (ManifoldTotalSpace G P)
    inferInstance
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
