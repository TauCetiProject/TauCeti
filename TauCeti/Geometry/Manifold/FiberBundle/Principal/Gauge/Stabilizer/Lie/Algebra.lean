/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Stabilizer
import Mathlib.Topology.Separation.Connected
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.DeformationComplex
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.Exponential

/-!
# The Lie algebra of the stabilizer of a connection: `H⁰_A(ad P)`

Let `P → B` be a smooth principal `G`-bundle and `A` a connection form on `P`. Its stabilizer in
the gauge group (`TauCeti.PrincipalBundle.gaugeStabilizer`) is the group of `A`-parallel gauge
functions. This file shows that its Lie algebra is the space `H⁰_A(ad P)` of parallel sections
of the adjoint bundle.

For a section `ξ` of the adjoint bundle, a tensorial zero-form, the gauge functions `exp(t ξ)` fix
`A` for every `t` exactly when `ξ` is parallel, `d_A ξ = dξ + [A, ξ] = 0`
(`TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`),
that is, when `ξ` lies in the kernel of the covariant derivative on sections of the adjoint
bundle (`forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv`, in the
same namespace). If `exp(t ξ)` fixes `A` for every `t`, the velocity `d_A ξ` of
`t ↦ Φ_{exp(t ξ)}^* A` at `t = 0`
(`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`) vanishes.
Conversely, `Φ_{exp(t ξ)}^* A (v)` is the image of `A(v)` under the time-`t` flow of the affine
vector field `a ↦ dξ(v) + [a, ξ(x)]` on `𝔤`, for `v` a tangent vector at `x`
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_mulInvariantExp_smul_apply`), and if
`d_A ξ = 0` this vector field vanishes at `A(v)`, so its flow fixes `A(v)`. This needs no flatness
of `A` and no assumption on the base. The central parallel sections `H⁰(𝔷_P)`, the Lie algebra of
the ineffective kernel `I_P` of the gauge action, a subgroup of the stabilizer
(`TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`), are
among these parallel sections.

For the trivial bundle whose gauge group is the group of units of the smooth functions into a
normed algebra, the same statements are `TauCeti.mgaugeAction_eq_self_iff` and
`TauCeti.forall_mgaugeAction_gaugeExp_smul_eq_self_iff`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`:
  the one-parameter groups `exp(t ξ)` in the stabilizer of `A` are those of the sections `ξ` with
  `d_A ξ = 0`, so the Lie algebra of the stabilizer is `H⁰_A(ad P)`.
* `forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: the same, with `H⁰_A(ad P)` the kernel of the
  covariant derivative on sections of the adjoint bundle.
* `TauCeti.PrincipalBundle.IsConnectionForm.mulInvariantExp_mem_gaugeStabilizer`: in particular
  `exp ρ` fixes `A` for every parallel section `ρ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.ker_adCovariantDeriv_le_of_gaugeStabilizer_le`: if the
  stabilizer of `A` fixes `A'`, then `A`-parallel sections are `A'`-parallel.
* `TauCeti.PrincipalBundle.IsConnectionForm.ker_adCovariantDeriv_eq_bot_of_finite_gaugeStabilizer`:
  if the stabilizer of `A` is finite, then `H⁰_A(ad P) = 0`.
* `hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul_of_mem_ker_adCovariantDeriv`, in the
  namespace `TauCeti.PrincipalBundle`: the infinitesimal action of `ξ ∈ H⁰_Θ` on a tensorial
  one-form `η` is `-d_{Θ + η} ξ`.
* `TauCeti.PrincipalBundle.gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer`: the
  stabilizer of `Θ` preserves `H⁰_Θ`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, Section 6 (stabilizers in the gauge group and
  their Lie algebras `H⁰`).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §1.2, p. 5 (the stabilizer of
  a connection and its Lie algebra `H⁰_A(ad P)`).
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

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

section Infinitesimal

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] [T2Space G]
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} {β : EG →L[ℝ] EG →L[ℝ] EG}

omit [IB.Boundaryless] in
/-- **The Lie algebra of the stabilizer of a connection form is `H⁰_A(ad P)`**: for a section `ξ`
of the adjoint bundle, the gauge functions `exp(t ξ)` fix the connection form `A` for every `t`
exactly when `ξ` is parallel, `d_A ξ = dξ + [A, ξ] = 0`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hξ : IsAdTensorialForm ξ) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val x 0 : GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ : gaugeGroup G P IB IG) ∈ gaugeStabilizer A) ↔
      gaugeCovariantDeriv β A ξ = 0 := by
  simp only [mem_gaugeStabilizer_iff]
  refine ⟨fun h ↦ SmoothBundleForm.ext_eval₁ fun x v ↦ ?_, fun hd t ↦
    SmoothBundleForm.ext_eval₁ fun x v ↦ ?_⟩
  · -- The orbit through `A` is constant, so its velocity `d_A ξ` at `t = 0` vanishes.
    have hv := hA.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul_of_isAdTensorialForm hβ hξ x v
      0
    simp only [h] at hv
    exact hv.unique (hasDerivAt_const 0 _)
  · -- `A(v)` is a zero of the vector field `a ↦ dξ(v) + [a, ξ(x)]`, so its flow fixes `A(v)`.
    have hc : mextDeriv ξ.val x ![v] + β (A.val x ![v]) (ξ.val x 0) = 0 := by
      rw [← gaugeCovariantDeriv_val, hd, ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply]
    have := FiniteDimensional.completeSpace ℝ EG
    refine (hA.mpullback_gaugeMap_mulInvariantExp_smul_apply hβ hξ t x v).trans
      (ContinuousLinearMap.affineExp_eq_self ?_)
    simpa using congrArg (t • ·) hc

omit [IB.Boundaryless] in
/-- **The Lie algebra of the stabilizer of a connection form is the kernel of its covariant
derivative** on sections of the adjoint bundle: `exp(t ξ)` fixes `A` for every `t` exactly when
`ξ ∈ ker (d_A : Ω⁰(ad P) → Ω¹(ad P)) = H⁰_A(ad P)`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (ξ : adTensorialForms G P IB IG 0) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := IG) (G := G)
        (t • (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0 :
          GroupLieAlgebra IG G),
        mulInvariantExp_mem_gaugeGroup ((mem_adTensorialForms.1 ξ.property).smul t)⟩ :
          gaugeGroup G P IB IG) ∈ gaugeStabilizer A) ↔
      ξ ∈ LinearMap.ker (adCovariantDeriv hβ hA) := by
  rw [forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff hβ hA
    (mem_adTensorialForms.1 ξ.property), mem_ker_adCovariantDeriv_iff hβ hA]

omit [IB.Boundaryless] in
/-- **The exponential of a parallel section fixes the connection**: if `d_A ρ = 0` for a section
`ρ` of the adjoint bundle, the gauge function `exp ρ` lies in the stabilizer of `A`. -/
theorem mulInvariantExp_mem_gaugeStabilizer
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    {ρ : adTensorialForms G P IB IG 0} (hρ : adCovariantDeriv hβ hA ρ = 0) :
    (⟨_, mulInvariantExp_mem_gaugeGroup (mem_adTensorialForms.1 ρ.property)⟩ :
      gaugeGroup G P IB IG) ∈ gaugeStabilizer A := by
  have h := (forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv hβ hA
    ρ).2 hρ 1
  simp only [one_smul] at h
  exact h

omit [IB.Boundaryless] in
/-- **The Lie algebra of the stabilizer is monotone**: if every gauge transformation fixing `A`
fixes `A'`, then every section of the adjoint bundle which is parallel for `A` is parallel for
`A'`. -/
theorem ker_adCovariantDeriv_le_of_gaugeStabilizer_le
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') (h : gaugeStabilizer A ≤ gaugeStabilizer A') :
    LinearMap.ker (adCovariantDeriv hβ hA) ≤ LinearMap.ker (adCovariantDeriv hβ hA') :=
  fun ξ hξ ↦
    (forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv hβ hA' ξ).1
      fun t ↦ h ((forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
        hβ hA ξ).2 hξ t)

omit [IB.Boundaryless] in
/-- **A connection with finite stabilizer has no parallel sections**: if only finitely many gauge
transformations fix `A`, then `H⁰_A(ad P) = 0`. For a parallel section `ξ` and a point `x`, the
curve `t ↦ exp(t ξ(x))` takes only finitely many values, so it is constant and `ξ(x) = 0`. -/
theorem ker_adCovariantDeriv_eq_bot_of_finite_gaugeStabilizer [Finite (gaugeStabilizer A)]
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) (hA : IsConnectionForm A) :
    LinearMap.ker (adCovariantDeriv hβ hA) = ⊥ := by
  have : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  refine (Submodule.eq_bot_iff _).2 fun ξ hξ ↦ Subtype.ext <| SmoothBundleForm.ext fun x v ↦ ?_
  rw [Subsingleton.elim v 0]
  set X : GroupLieAlgebra IG G :=
    (ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0).val x 0
  have hmem := (forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv
    hβ hA ξ).2 hξ
  have hfin : (Set.range fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • X)).Finite := by
    refine (Set.finite_range fun u : gaugeStabilizer A ↦
      ((u : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G) x).subset ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨_, hmem t⟩, rfl⟩
  have hcont : Continuous fun t : ℝ ↦ mulInvariantExp (I := IG) (G := G) (t • X) :=
    (contMDiff_mulInvariantExp_smul X).continuous
  -- A connected finite subset of a Hausdorff group has at most one point.
  have hsub := Set.not_nontrivial_iff.1 fun h ↦
    (isPreconnected_range hcont).infinite_of_nontrivial h hfin
  have hX : X = 0 := (forall_mulInvariantExp_smul_eq_one_iff (I := IG) (G := G)).1 fun t ↦ by
    rw [← mulInvariantExp_zero (I := IG) (G := G), ← zero_smul ℝ X]
    exact hsub ⟨t, rfl⟩ ⟨0, rfl⟩
  rw [Submodule.coe_zero, SmoothBundleForm.val_zero_apply]
  exact hX

end Infinitesimal

end IsConnectionForm

/-! ### The action of the stabilizer on tensorial forms -/

section Action

variable [IG.Boundaryless] [FiniteDimensional ℝ EG] {β : EG →L[ℝ] EG →L[ℝ] EG}
  (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {Θ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hΘ : IsConnectionForm Θ)

/-- **The infinitesimal action of the stabilizer on one-forms.** Let `ξ` be a parallel section of
`ad P`, so that the gauge transformations `g_t = exp(t ξ)` fix the connection form `Θ`. With the
left convention `g · η = Φ_(g⁻¹)^* η`, they move a tensorial one-form `η` with velocity
`-d_{Θ + η} ξ` at `t = 0`, the infinitesimal gauge action of `ξ` at the connection `Θ + η`. -/
theorem hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul_of_mem_ker_adCovariantDeriv
    [T2Space G] (η : adTensorialForms G P IB IG 1) (ξ : LinearMap.ker (adCovariantDeriv hβ hΘ))
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    HasDerivAt (fun t : ℝ ↦ (SmoothForm.mpullback
        (gaugeMap fun y ↦ (mulInvariantExp (I := IG) (G := G)
          (t • (ξ : adTensorialForms G P IB IG 0).val.val y 0 : GroupLieAlgebra IG G))⁻¹)
        (contMDiff_gaugeMap (t • (ξ : adTensorialForms G P IB IG
          0).val).contMDiff_apply_zero.mulInvariantExp.inv) (η : SmoothForm _ _ EG 1)).val x ![v])
      (-(adCovariantDeriv hβ (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))
        (ξ : adTensorialForms G P IB IG 0)).val.val x ![v]) 0 := by
  have h₁ := hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul hβ
    (hΘ.add_isAdTensorialForm (mem_adTensorialForms.1 η.property))
    (ξ : adTensorialForms G P IB IG 0).val x v
  have h₀ := hasDerivAt_mpullback_gaugeMap_inv_mulInvariantExp_smul hβ hΘ
    (ξ : adTensorialForms G P IB IG 0).val x v
  have hξ := (mem_ker_adCovariantDeriv_iff hβ hΘ).1 ξ.property
  convert h₁.sub h₀ using 1
  · funext t
    simp
  · rw [hξ]
    simp

/-- The stabilizer of a connection form `Θ` preserves the space `H⁰_Θ` of parallel sections of
`ad P`. -/
theorem gaugePullback_mem_ker_adCovariantDeriv_of_mem_gaugeStabilizer {u : gaugeGroup G P IB IG}
    (hu : u ∈ gaugeStabilizer Θ) {ξ : adTensorialForms G P IB IG 0}
    (hξ : ξ ∈ LinearMap.ker (adCovariantDeriv hβ hΘ)) :
    gaugePullback u ξ ∈ LinearMap.ker (adCovariantDeriv hβ hΘ) := by
  have h := gaugePullback_mem_ker_adCovariantDeriv hβ hΘ u hξ
  rw [mem_ker_adCovariantDeriv_iff] at h ⊢
  rwa [mem_gaugeStabilizer_iff.1 hu] at h

end Action

end TauCeti.PrincipalBundle
