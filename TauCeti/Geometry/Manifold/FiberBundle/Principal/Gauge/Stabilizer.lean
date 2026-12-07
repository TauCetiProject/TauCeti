/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The stabilizer of a connection in the gauge group and its Lie algebra

Let `P → B` be a smooth principal `G`-bundle. Its gauge group acts on the right on the forms on
the total space by pullback, `φ ↦ Φ_u^* φ` along `Φ_u(x) = x · u(x)`. The **stabilizer** of a
form `φ` (`TauCeti.PrincipalBundle.gaugeStabilizer`) is the subgroup of gauge functions `u` with
`Φ_u^* φ = φ`. For a connection form `A` it is the isotropy group of the gauge action at `A`.
Stabilizers along an orbit are conjugate: `u` fixes `Φ_v^* φ` exactly when `v u v⁻¹` fixes `φ`
(`TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`). The ineffective kernel
`I_P` of the gauge action on connections is the intersection of the stabilizers of all connection
forms (`TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_iInf_gaugeStabilizer`).

**Parallel gauge functions.** Since `Φ_u^* A = Ad(u⁻¹) A + u^* θ` for the left Maurer–Cartan form
`θ`, a gauge function fixes `A` exactly when

`u^* θ + Ad(u⁻¹) A - A = 0`

(`mem_gaugeStabilizer_iff_forall_add_sub_eq_zero`, in the namespace
`TauCeti.PrincipalBundle.IsConnectionForm`). For a matrix group the left side is
`u⁻¹ (du + [A, u])`, the covariant derivative of `u` read as a section of the group bundle
`P ×_conj G`: the stabilizer of `A` is the group of `A`-parallel gauge functions.

**The Lie algebra of the stabilizer is `H⁰_A(ad P)`.** For a section `ξ` of the adjoint bundle,
a tensorial zero-form, the gauge functions `exp(t ξ)` fix `A` for every `t` exactly when `ξ` is
parallel, `d_A ξ = dξ + [A, ξ] = 0`
(`TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`),
that is, when `ξ` lies in the kernel of the covariant derivative on sections of the adjoint
bundle (`forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff_mem_ker_adCovariantDeriv`, in the
same namespace). If `exp(t ξ)` fixes `A` for every `t`, the velocity `d_A ξ` of
`t ↦ Φ_{exp(t ξ)}^* A` at `t = 0`
(`TauCeti.PrincipalBundle.hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul`) vanishes.
Conversely, `Φ_{exp((t + s) ξ)} = Φ_{exp(t ξ)} ∘ Φ_{exp(s ξ)}`, so the same formula at the
connection form `A_t = Φ_{exp(t ξ)}^* A` shows that at each point `x` and tangent vector `v` the
curve `a(t) = A_t(v)` solves the linear differential equation

`a'(t) = dξ(v) + [a(t), ξ(x)]`.

If `d_A ξ = 0`, the constant `A(v)` solves the same equation, and both start at `A(v)`, so they
agree for all `t` by uniqueness of solutions of Lipschitz differential equations. This needs no
closed formula for the differential of the exponential of `G`, no flatness of `A` and no
assumption on the base. The central parallel sections `H⁰(𝔷_P)`, the Lie algebra of the subgroup
`I_P` of the stabilizer
(`TauCeti.PrincipalBundle.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff`), are
among these parallel sections.

For the trivial bundle whose gauge group is the group of units of the smooth functions into a
normed algebra, the same statements are `TauCeti.mgaugeAction_eq_self_iff` and
`TauCeti.forall_mgaugeAction_gaugeExp_smul_eq_self_iff`.

## Main definitions

* `TauCeti.PrincipalBundle.gaugeStabilizer`: the stabilizer of a form on the total space in the
  gauge group.

## Main results

* `TauCeti.PrincipalBundle.mem_gaugeStabilizer_mpullback_gaugeMap_iff`: stabilizers along a gauge
  orbit are conjugate.
* `TauCeti.PrincipalBundle.gaugeIneffectiveKernel_eq_iInf_gaugeStabilizer`: the ineffective kernel
  is the intersection of the stabilizers of the connection forms.
* `mem_gaugeStabilizer_iff_forall_add_sub_eq_zero`, in the namespace
  `TauCeti.PrincipalBundle.IsConnectionForm`: the stabilizer of a connection form `A` consists of
  the gauge functions with `u^* θ + Ad(u⁻¹) A - A = 0`.
* `TauCeti.PrincipalBundle.IsConnectionForm.forall_mulInvariantExp_smul_mem_gaugeStabilizer_iff`:
  the one-parameter groups `exp(t ξ)` in the stabilizer of `A` are those of the sections `ξ` with
  `d_A ξ = 0`, so the Lie algebra of the stabilizer is `H⁰_A(ad P)`.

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

/-! ### The stabilizer of a form -/

section Stabilizer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The **stabilizer of a form in the gauge group**: the gauge functions `u` with `Φ_u^* φ = φ`,
for the pullback along `Φ_u(x) = x · u(x)`. For a connection form `A` this is the isotropy group
of the gauge action on connections at `A`. -/
def gaugeStabilizer (φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
    Subgroup (gaugeGroup G P IB IG) where
  carrier := {u | SmoothForm.mpullback (gaugeMap u)
    (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ = φ}
  one_mem' := mpullback_gaugeMap_one φ
  mul_mem' {u v} hu hv :=
    (mpullback_gaugeMap_mul u.property (contMDiff_of_mem_gaugeGroup v.property) φ).trans
      (by rw [hu, hv])
  inv_mem' {u} hu := by
    -- Unfold membership in the carrier, a set-builder, to the equation it records.
    change SmoothForm.mpullback _ _ φ = φ
    conv_lhs => rw [← hu]
    exact mpullback_gaugeMap_inv_mpullback_gaugeMap u φ

/-- A gauge function lies in the stabilizer of `φ` exactly when it fixes `φ`. -/
theorem mem_gaugeStabilizer_iff {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k}
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer φ ↔ SmoothForm.mpullback (gaugeMap u)
      (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup u.property)) φ = φ :=
  Iff.rfl

/-- **Stabilizers along a gauge orbit are conjugate**: `u` fixes `Φ_v^* φ` exactly when `v u v⁻¹`
fixes `φ`, since `Φ_u^* Φ_v^* φ = Φ_{v u}^* φ`. -/
theorem mem_gaugeStabilizer_mpullback_gaugeMap_iff
    {φ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k} {u v : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer (SmoothForm.mpullback (gaugeMap v)
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup v.property)) φ) ↔
      v * u * v⁻¹ ∈ gaugeStabilizer φ := by
  rw [mem_gaugeStabilizer_iff, mem_gaugeStabilizer_iff]
  -- `Φ_{a b}^* ψ = Φ_b^* (Φ_a^* ψ)`, for products in the gauge group.
  have hmul (a b : gaugeGroup G P IB IG)
      (ψ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) F k) :
      SmoothForm.mpullback (gaugeMap ((a * b : gaugeGroup G P IB IG) : ManifoldTotalSpace G P → G))
          (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup (a * b).property)) ψ =
        SmoothForm.mpullback (gaugeMap b) (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          b.property)) (SmoothForm.mpullback (gaugeMap a)
            (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup a.property)) ψ) :=
    mpullback_gaugeMap_mul a.property (contMDiff_of_mem_gaugeGroup b.property) ψ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hmul, hmul, h]
    exact mpullback_gaugeMap_inv_mpullback_gaugeMap v φ
  · rw [← hmul]
    conv_rhs => rw [← h]
    rw [← hmul, inv_mul_cancel_right]

end Stabilizer

/-- **The ineffective kernel is the intersection of the stabilizers of the connection forms.** -/
theorem gaugeIneffectiveKernel_eq_iInf_gaugeStabilizer :
    gaugeIneffectiveKernel G P IB IG =
      ⨅ (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (_ : IsConnectionForm A),
        gaugeStabilizer A := by
  ext u
  simp only [mem_gaugeIneffectiveKernel_iff, Subgroup.mem_iInf, mem_gaugeStabilizer_iff]

/-- The ineffective kernel fixes every connection form. -/
theorem gaugeIneffectiveKernel_le_gaugeStabilizer
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A) :
    gaugeIneffectiveKernel G P IB IG ≤ gaugeStabilizer A :=
  fun _ hu ↦ mem_gaugeIneffectiveKernel_iff.1 hu A hA

namespace IsConnectionForm

variable {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- **The stabilizer of a connection form consists of its parallel gauge functions**: a gauge
function `u` fixes `A` exactly when `u^* θ + Ad(u⁻¹) A - A = 0` at every tangent vector, where `θ`
is the left Maurer–Cartan form. For a matrix group the left side is `u⁻¹ (du + [A, u])`, the
covariant derivative of `u` as a section of the group bundle `P ×_conj G`. -/
theorem mem_gaugeStabilizer_iff_forall_add_sub_eq_zero (hA : IsConnectionForm A)
    {u : gaugeGroup G P IB IG} :
    u ∈ gaugeStabilizer A ↔ ∀ (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      -- The values are read in the model space `EG` of the Lie algebra.
      (show EG from (SmoothForm.mpullback (u : ManifoldTotalSpace G P → G)
          (contMDiff_of_mem_gaugeGroup u.property) (leftMaurerCartanForm IG G)).val x ![v]) +
        (show EG from Lie.adjointContinuousLinearMap (I := IG)
          ((u : ManifoldTotalSpace G P → G) x)⁻¹ (A.val x ![v])) - A.val x ![v] = 0 := by
  rw [mem_gaugeStabilizer_iff, SmoothBundleForm.ext_eval₁_iff]
  refine forall₂_congr fun x v ↦ ?_
  -- `Φ_u^* A = Ad(u⁻¹) A + u^* θ`.
  rw [← hA.mpullback_gaugeMap_apply_sub_mpullback_apply (contMDiff_of_mem_gaugeGroup u.property),
    add_sub_cancel, sub_eq_zero]

section Infinitesimal

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] [T2Space G]
  {ξ : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 0} {β : EG →L[ℝ] EG →L[ℝ] EG}

omit [PrincipalBundle G P] [IB.Boundaryless] in
variable (A ξ) in
/-- The curve `t ↦ Φ_{exp(t ξ)}^* A` of forms through `A`, for the maps `x ↦ x · exp(t ξ(x))`. -/
private def expGaugeOrbit (t : ℝ) : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1 :=
  SmoothForm.mpullback
    (gaugeMap fun y ↦ mulInvariantExp (I := IG) (G := G) (t • ξ.val y 0 : GroupLieAlgebra IG G))
    (contMDiff_gaugeMap (t • ξ).contMDiff_apply_zero.mulInvariantExp) A

omit [IB.Boundaryless] in
/-- The curve `t ↦ Φ_{exp(t ξ)}^* A` starts at `A`. -/
private theorem expGaugeOrbit_zero : expGaugeOrbit A ξ 0 = A := by
  rw [expGaugeOrbit, SmoothForm.mpullback_congr _ contMDiff_id ?_ A, SmoothForm.mpullback_id,
    LinearMap.id_apply]
  -- `exp(0 X) = 1`, stated in the Lie algebra rather than in the fibres of the trivial bundle where
  -- the values of `ξ` live.
  have key : ∀ X : GroupLieAlgebra IG G, mulInvariantExp (I := IG) (G := G) ((0 : ℝ) • X) = 1 :=
    fun X ↦ by rw [zero_smul, mulInvariantExp_zero]
  funext y
  rw [gaugeMap_apply]
  refine (congrArg (fun g : G ↦ op g • y) (key _)).trans ?_
  rw [op_one, one_smul, id]

omit [IB.Boundaryless] in
/-- The curve `t ↦ Φ_{exp(t ξ)}^* A` is the orbit of a one-parameter group: by the law
`exp((t + s) X) = exp(t X) exp(s X)`, its value at `t + s` is `Φ_{exp(s ξ)}^*` of its value at
`t`. -/
private theorem expGaugeOrbit_add (hξ : IsAdTensorialForm ξ) (t s : ℝ) :
    expGaugeOrbit A ξ (t + s) = expGaugeOrbit (expGaugeOrbit A ξ t) ξ s := by
  refine (SmoothForm.mpullback_congr _ (contMDiff_gaugeMap
    ((t • ξ).contMDiff_apply_zero.mulInvariantExp.mul
      (s • ξ).contMDiff_apply_zero.mulInvariantExp))
    (congrArg gaugeMap (funext fun y ↦ ?_)) A).trans
    (mpullback_gaugeMap_mul (mulInvariantExp_mem_gaugeGroup (hξ.smul t))
      (s • ξ).contMDiff_apply_zero.mulInvariantExp A)
  exact mulInvariantExp_add_smul (I := IG) (G := G) (ξ.val y 0 : GroupLieAlgebra IG G) t s

omit [IB.Boundaryless] in
/-- **The velocity of the gauge orbit along `exp(t ξ)` at every time**: the curve
`t ↦ (Φ_{exp(t ξ)}^* A)(v)` has derivative `d_{A_t} ξ (v)` at `t`, for the connection form
`A_t = Φ_{exp(t ξ)}^* A`. -/
private theorem hasDerivAt_expGaugeOrbit (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hA : IsConnectionForm A) (hξ : IsAdTensorialForm ξ) (x : ManifoldTotalSpace G P)
    (v : TangentSpace (IB.prod IG) x) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (expGaugeOrbit A ξ r).val x ![v])
      ((gaugeCovariantDeriv β (expGaugeOrbit A ξ t) ξ).val x ![v]) t := by
  -- The velocity at `s = 0` of `s ↦ Φ_{exp(s ξ)}^* A_t`, which is the curve shifted by `t`.
  have h := hasDerivAt_mpullback_gaugeMap_mulInvariantExp_smul hβ
    (hA.mpullback_gaugeMap (mulInvariantExp_mem_gaugeGroup (hξ.smul t))) ξ x v
  have hshift : HasDerivAt (fun s : ℝ ↦ (expGaugeOrbit A ξ (t + s)).val x ![v])
      ((gaugeCovariantDeriv β (expGaugeOrbit A ξ t) ξ).val x ![v]) (t - t) := by
    rw [sub_self]
    refine h.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
    -- The curve of `h` is `expGaugeOrbit (expGaugeOrbit A ξ t) ξ`, with its definition unfolded.
    change (expGaugeOrbit A ξ (t + s)).val x ![v] =
      (expGaugeOrbit (expGaugeOrbit A ξ t) ξ s).val x ![v]
    rw [expGaugeOrbit_add hξ]
  exact (hshift.comp_sub_const t t).congr_of_eventuallyEq
    (.of_forall fun r ↦ by simp only [add_sub_cancel])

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
  -- `exp(t ξ)` fixes `A` exactly when `expGaugeOrbit A ξ t = A`, by the definition of that curve.
  change (∀ t, expGaugeOrbit A ξ t = A) ↔ _
  refine ⟨fun h ↦ SmoothBundleForm.ext_eval₁ fun x v ↦ ?_, fun hd t ↦ ?_⟩
  · -- The orbit through `A` is constant, so its velocity `d_A ξ` at `t = 0` vanishes.
    have hd := hasDerivAt_expGaugeOrbit hβ hA hξ x v 0
    simp only [h] at hd
    exact hd.unique (hasDerivAt_const 0 _)
  refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
  -- Both the orbit `t ↦ A_t(v)` and the constant `A(v)` solve `a' = dξ(v) + [a, ξ(x)]`.
  have hc : mextDeriv ξ.val x ![v] + β (A.val x ![v]) (ξ.val x 0) = 0 := by
    rw [← gaugeCovariantDeriv_val, hd]
    rfl
  have hode := ODE_solution_unique_univ (s := fun _ ↦ Set.univ) (t₀ := 0)
    (v := fun _ a ↦ mextDeriv ξ.val x ![v] + β a (ξ.val x 0))
    (fun _ ↦ ((LipschitzWith.const _).add (β.flip (ξ.val x 0)).lipschitzWith).lipschitzOnWith)
    (fun r ↦ ⟨(hasDerivAt_expGaugeOrbit hβ hA hξ x v r).congr_deriv
      (gaugeCovariantDeriv_val β _ ξ x ![v]), Set.mem_univ _⟩)
    (fun _ ↦ ⟨(hasDerivAt_const _ (A.val x ![v])).congr_deriv hc.symm, Set.mem_univ _⟩)
    (by rw [expGaugeOrbit_zero])
  exact congrFun hode t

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
    (mem_adTensorialForms.1 ξ.property), LinearMap.mem_ker, ← coe_adCovariantDeriv hβ hA ξ]
  exact ZeroMemClass.coe_eq_zero

end Infinitesimal

end IsConnectionForm

end TauCeti.PrincipalBundle
