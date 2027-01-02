/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.LocallyConvex.CompactSupport
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.MeasureTheory.Integral.StrongDual
import TauCeti.Topology.Algebra.Module.OpenQuotient

/-!
# Weak integrals in locally convex spaces

Let `f` be a function on a measure space with values in a real topological vector space `E`. A
vector `v` is the weak integral of `f` if `ℓ v = ∫ ℓ (f x) dμ` for every continuous linear
functional `ℓ` on `E`. If `E` is Hausdorff and locally convex, there is at most one such `v`.

The main result is an existence theorem which does not ask for compact support. If `E` is complete
and locally convex, and `f` is a continuous function on a separable space such that `p ∘ f` is
integrable for every continuous seminorm `p` of `E`, then `f` has a weak integral. It is the limit
of vectors which approximate the Bochner integrals of `f` in the completions of `E` for the
seminorms `p`. This is the integral needed for a rapidly decreasing function `Φ` on a group which
acts on a Fréchet space with at most polynomial growth, where `f g = Φ g • π g v`.

## Main definitions

* `TauCeti.HasWeakIntegral f μ v`: the vector `v` is the weak integral of `f`.

## Main results

* `TauCeti.exists_hasWeakIntegral`: existence, for continuous functions which are integrable in
  every continuous seminorm.
* `TauCeti.HasWeakIntegral.unique`: uniqueness.
* `TauCeti.HasWeakIntegral.map`, `TauCeti.HasWeakIntegral.apply_eq_integral`: continuous linear maps
  commute with the weak integral.
* `TauCeti.HasWeakIntegral.seminorm_le`: `p v ≤ ∫ p (f x) dμ`.
* `TauCeti.HasWeakIntegral.mem`: a closed subspace which contains almost all values of `f` contains
  the weak integral.
* `MeasureTheory.Integrable.hasWeakIntegral`, `TauCeti.PettisIntegrable.hasWeakIntegral`,
  `ContinuousMap.hasWeakIntegral_compactSupportIntegral`: the Bochner integral, the Pettis integral
  and the integral of a continuous map with compact support are weak integrals.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., Definition 3.26 and Theorem 3.27.
-/

public section

open Filter MeasureTheory TopologicalSpace Set Topology

namespace TauCeti

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The vector `v` is the **weak integral** of `f` with respect to `μ`: for every continuous real
linear functional `ℓ` the function `ℓ ∘ f` is integrable with integral `ℓ v`. -/
def HasWeakIntegral (f : X → E) (μ : Measure X) (v : E) : Prop :=
  ∀ ℓ : StrongDual ℝ E, Integrable (fun x ↦ ℓ (f x)) μ ∧ ∫ x, ℓ (f x) ∂μ = ℓ v

theorem hasWeakIntegral_iff {f : X → E} {v : E} :
    HasWeakIntegral f μ v ↔
      ∀ ℓ : StrongDual ℝ E, Integrable (fun x ↦ ℓ (f x)) μ ∧ ∫ x, ℓ (f x) ∂μ = ℓ v :=
  Iff.rfl

/-- A Bochner integral is a weak integral. -/
theorem _root_.MeasureTheory.Integrable.hasWeakIntegral {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {f : X → V} (hf : Integrable f μ) :
    HasWeakIntegral f μ (∫ x, f x ∂μ) :=
  fun ℓ ↦ ⟨ℓ.integrable_comp hf, ℓ.integral_comp_comm hf⟩

/-- The integral of a continuous map with compact support is a weak integral. -/
theorem _root_.ContinuousMap.hasWeakIntegral_compactSupportIntegral [TopologicalSpace X]
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [UniformSpace V] [IsUniformAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [CompleteSpace V] (f : C(X, V)) (hf : HasCompactSupport f) :
    HasWeakIntegral f μ (f.compactSupportIntegral μ hf) := fun ℓ ↦
  ⟨(ℓ.continuous.comp f.continuous).integrable_of_hasCompactSupport (hf.comp_left (map_zero ℓ)),
    (ℓ.apply_compactSupportIntegral μ f hf).symm⟩

namespace HasWeakIntegral

variable {f f' : X → E} {v v' : E}

/-- The weak integral depends only on the function up to equality almost everywhere. -/
protected theorem congr (h : HasWeakIntegral f μ v) (hf : f =ᵐ[μ] f') : HasWeakIntegral f' μ v :=
  fun ℓ ↦ by
    have hℓ : (fun x ↦ ℓ (f x)) =ᵐ[μ] fun x ↦ ℓ (f' x) := hf.fun_comp ℓ
    exact ⟨(h ℓ).1.congr hℓ, (integral_congr_ae hℓ).symm.trans (h ℓ).2⟩

theorem _root_.TauCeti.hasWeakIntegral_congr (hf : f =ᵐ[μ] f') :
    HasWeakIntegral f μ v ↔ HasWeakIntegral f' μ v :=
  ⟨fun h ↦ h.congr hf, fun h ↦ h.congr hf.symm⟩

protected theorem zero : HasWeakIntegral (0 : X → E) μ 0 := fun ℓ ↦ by simp

protected theorem add (h : HasWeakIntegral f μ v) (h' : HasWeakIntegral f' μ v') :
    HasWeakIntegral (f + f') μ (v + v') := fun ℓ ↦ by
  simp only [Pi.add_apply, map_add]
  exact ⟨(h ℓ).1.add (h' ℓ).1, by rw [integral_add (h ℓ).1 (h' ℓ).1, (h ℓ).2, (h' ℓ).2]⟩

/-- **Continuous linear maps commute with the weak integral.** The map may be linear over any scalar
ring `𝕜` whose action is compatible with the real one, such as `ℂ`. -/
protected theorem map {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E] [Module 𝕜 F]
    [LinearMap.CompatibleSMul E F ℝ 𝕜] (h : HasWeakIntegral f μ v) (T : E →L[𝕜] F) :
    HasWeakIntegral (fun x ↦ T (f x)) μ (T v) := fun ℓ ↦ by
  simpa using h (ℓ ∘L T.restrictScalars ℝ)

protected theorem const_smul {R : Type*} [Monoid R] [DistribMulAction R E] [SMulCommClass R ℝ E]
    [ContinuousConstSMul R E] (h : HasWeakIntegral f μ v) (c : R) :
    HasWeakIntegral (c • f) μ (c • v) :=
  h.map (𝕜 := ℝ) ⟨DistribSMul.toLinearMap ℝ E c, continuous_const_smul c⟩

protected theorem neg [IsTopologicalAddGroup E] (h : HasWeakIntegral f μ v) :
    HasWeakIntegral (-f) μ (-v) := by
  simpa [Pi.neg_def] using h.map (-ContinuousLinearMap.id ℝ E)

protected theorem sub [IsTopologicalAddGroup E] (h : HasWeakIntegral f μ v)
    (h' : HasWeakIntegral f' μ v') : HasWeakIntegral (f - f') μ (v - v') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- **Change of variables** along a measure preserving map. -/
theorem comp_measurePreserving {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (h : HasWeakIntegral f μ v) {φ : Y → X} (hφ : MeasurePreserving φ ν μ) :
    HasWeakIntegral (fun y ↦ f (φ y)) ν v := fun ℓ ↦
  ⟨hφ.integrable_comp_of_integrable (h ℓ).1, by
    rw [← (h ℓ).2, ← hφ.map_eq, integral_map hφ.aemeasurable
      (hφ.map_eq.symm ▸ (h ℓ).1.aestronglyMeasurable)]⟩

/-- A continuous linear map `T` into a Banach space takes the weak integral of `f` to the Bochner
integral of `T ∘ f`, if the latter function is integrable. -/
theorem apply_eq_integral {𝕜 V : Type*} [Semiring 𝕜] [Module 𝕜 E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [Module 𝕜 V] [LinearMap.CompatibleSMul E V ℝ 𝕜]
    (h : HasWeakIntegral f μ v) (T : E →L[𝕜] V) (hT : Integrable (fun x ↦ T (f x)) μ) :
    T v = ∫ x, T (f x) ∂μ :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦
    (h.map T ℓ).2.symm.trans (hT.hasWeakIntegral ℓ).2

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E]

/-- A continuous functional which is linear over `𝕜 = ℝ` or `𝕜 = ℂ` takes a weakly integrable
function to an integrable one. -/
theorem integrable_apply (h : HasWeakIntegral f μ v) (ℓ : StrongDual 𝕜 E) :
    Integrable (fun x ↦ ℓ (f x)) μ :=
  integrable_strongDual_apply_of_real (fun ℓ ↦ (h ℓ).1) ℓ

/-- The weak integral is characterized by the functionals linear over `𝕜 = ℝ` or `𝕜 = ℂ`. -/
theorem integral_apply (h : HasWeakIntegral f μ v) (ℓ : StrongDual 𝕜 E) :
    ∫ x, ℓ (f x) ∂μ = ℓ v :=
  (strongDual_apply_eq_integral_of_real (fun ℓ ↦ (h ℓ).1) (fun ℓ ↦ (h ℓ).2.symm) ℓ).symm

variable (𝕜) in
/-- The weak integral is unique if the continuous functionals linear over `𝕜 = ℝ` or `𝕜 = ℂ`
separate points, for instance in a Hausdorff locally convex space. -/
theorem unique [SeparatingDual 𝕜 E] (h : HasWeakIntegral f μ v) (h' : HasWeakIntegral f μ v') :
    v = v' :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun ℓ ↦
    (h.integral_apply ℓ).symm.trans (h'.integral_apply ℓ)

variable (𝕜) in
/-- Over `𝕜 = ℝ` or `𝕜 = ℂ` the weak integral may be tested on the functionals linear over `𝕜`: a
real functional is the real part of such a functional. -/
theorem _root_.TauCeti.hasWeakIntegral_iff_forall_strongDual [ContinuousConstSMul 𝕜 E] :
    HasWeakIntegral f μ v ↔
      ∀ ℓ : StrongDual 𝕜 E, Integrable (fun x ↦ ℓ (f x)) μ ∧ ∫ x, ℓ (f x) ∂μ = ℓ v :=
  ⟨fun h ℓ ↦ ⟨h.integrable_apply ℓ, h.integral_apply ℓ⟩, fun h ℓ ↦
    ⟨integrable_strongDual_real_apply (fun ℓ ↦ (h ℓ).1) ℓ,
      (strongDual_real_apply_eq_integral (fun ℓ ↦ (h ℓ).1) (fun ℓ ↦ (h ℓ).2.symm) ℓ).symm⟩⟩

/-- **The triangle inequality**: `p v ≤ ∫ p (f x) dμ` for a continuous seminorm `p`. -/
theorem seminorm_le [IsTopologicalAddGroup E] (h : HasWeakIntegral f μ v) {p : Seminorm 𝕜 E}
    (hp : Continuous p) (hpf : Integrable (fun x ↦ p (f x)) μ) : p v ≤ ∫ x, p (f x) ∂μ := by
  obtain ⟨g, hg, hle⟩ := p.exists_dual_apply_eq_and_norm_le v
  let ℓ : StrongDual 𝕜 E := ⟨g, continuous_of_continuousAt_zero g <| by
    simpa [ContinuousAt] using squeeze_zero_norm hle (hp.tendsto' 0 0 (map_zero p))⟩
  calc p v = ‖g v‖ := by rw [hg, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p v)]
    _ = ‖∫ x, ℓ (f x) ∂μ‖ := congrArg norm (h.integral_apply ℓ).symm
    _ ≤ ∫ x, p (f x) ∂μ := norm_integral_le_of_norm_le hpf (.of_forall fun x ↦ hle (f x))

/-- **A closed subspace which contains almost all values of `f` contains the weak integral.** -/
theorem mem [PolynormableSpace 𝕜 E] (h : HasWeakIntegral f μ v) {W : Submodule 𝕜 E}
    (hW : IsClosed (W : Set E)) (hf : ∀ᵐ x ∂μ, f x ∈ W) : v ∈ W := by
  have := PolynormableSpace.isTopologicalAddGroup (𝕜 := 𝕜) (E := E)
  have := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  have := IsScalarTower.continuousSMul (M := ℝ) (α := E) 𝕜
  have : IsClosed (W.restrictScalars ℝ : Set E) := hW
  have h0 : (fun x ↦ (W.restrictScalars ℝ).mkQL (f x)) =ᵐ[μ] 0 :=
    hf.mono fun x hx ↦ by simpa using hx
  simpa using ((h.map (W.restrictScalars ℝ).mkQL).congr h0).unique ℝ .zero

end RCLike

end HasWeakIntegral

/-- The Pettis integral of a Pettis integrable function with values in a normed space over `𝕜 = ℝ`
or `𝕜 = ℂ` is a weak integral. -/
theorem PettisIntegrable.hasWeakIntegral {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [Module ℝ V] [IsScalarTower ℝ 𝕜 V] {f : X → V}
    (hf : PettisIntegrable 𝕜 f μ) : HasWeakIntegral f μ (pettisIntegral 𝕜 μ f) :=
  (hasWeakIntegral_iff_forall_strongDual 𝕜).2 fun ℓ ↦
    ⟨weaklyIntegrable_iff.1 hf.weaklyIntegrable ℓ, (hf.strongDual_apply_pettisIntegral ℓ).symm⟩

/-! ### Existence -/

/-- For a seminorm `p` with `p ∘ f` integrable, some vector is nearly the weak integral of `f` for
all functionals bounded by `p`: approximate the Bochner integral in the completion for `p`. -/
private theorem exists_forall_norm_apply_sub_integral_le {𝕜 V : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [SeparableSpace X] [OpensMeasurableSpace X] [AddCommGroup V] [Module 𝕜 V]
    (p : Seminorm 𝕜 V) {f : X → V} (hf : ∀ y, Continuous fun x ↦ p (f x - y))
    (hi : Integrable (fun x ↦ p (f x)) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v, ∀ ℓ : V →ₗ[𝕜] 𝕜, (∀ y, ‖ℓ y‖ ≤ p y) → ‖ℓ v - ∫ x, ℓ (f x) ∂μ‖ ≤ ε := by
  let _ : SeminormedAddCommGroup V := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  -- The norm of this instance is `p` by construction.
  have hnorm (y : V) : ‖y‖ = p y := rfl
  let _ : NormedSpace 𝕜 V := ⟨fun a b ↦ by simpa only [hnorm] using (map_smul_eq_mul p a b).le⟩
  let _ : NormedSpace ℝ (UniformSpace.Completion V) := .restrictScalars ℝ 𝕜 _
  let j : V →L[𝕜] UniformSpace.Completion V := UniformSpace.Completion.toComplL
  have hj (y : V) : ‖j y‖ = p y := (UniformSpace.Completion.norm_coe y).trans (hnorm y)
  have hjf : Continuous fun x ↦ j (f x) := j.continuous.comp <| continuous_iff_continuousAt.2
    fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 <| by
      simpa only [hnorm] using (hf (f x)).tendsto' x 0 (by simp)
  have hint : Integrable (fun x ↦ j (f x)) μ := by
    borelize (UniformSpace.Completion V)
    exact (integrable_norm_iff (stronglyMeasurable_iff_measurable_separable.2
      ⟨hjf.measurable, isSeparable_range hjf⟩).aestronglyMeasurable).1 (by simpa only [hj] using hi)
  obtain ⟨v, hv⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt (∫ x, j (f x) ∂μ) hε
  refine ⟨v, fun ℓ hℓ ↦ ?_⟩
  have hℓ' (y : V) : ‖ℓ y‖ ≤ 1 * ‖j y‖ := by simpa only [one_mul, hj] using hℓ y
  have hdense : DenseRange j := UniformSpace.Completion.denseRange_coe
  have hext (y : V) : ℓ.extendOfNorm j (j y) = ℓ y := LinearMap.extendOfNorm_eq hdense ⟨1, hℓ'⟩ y
  calc ‖ℓ v - ∫ x, ℓ (f x) ∂μ‖ = ‖ℓ.extendOfNorm j (j v - ∫ x, j (f x) ∂μ)‖ := by
        rw [map_sub, ← ContinuousLinearMap.integral_comp_comm _ hint]
        simp only [hext]
    _ ≤ 1 * ‖j v - ∫ x, j (f x) ∂μ‖ := LinearMap.norm_extendOfNorm_apply_le hdense 1 hℓ' _
    _ ≤ ε := by rw [one_mul, ← dist_eq_norm, dist_comm]; exact hv.le

/-- **Existence of weak integrals.** Let `f` be a continuous function on a separable space with
values in a complete locally convex space over `𝕜 = ℝ` or `𝕜 = ℂ`. If `p ∘ f` is integrable for
every continuous seminorm `p`, then `f` has a weak integral. -/
theorem exists_hasWeakIntegral (𝕜 : Type*) [RCLike 𝕜] [TopologicalSpace X] [SeparableSpace X]
    [OpensMeasurableSpace X] {V : Type*} [AddCommGroup V] [Module ℝ V] [Module 𝕜 V]
    [IsScalarTower ℝ 𝕜 V] [UniformSpace V] [IsUniformAddGroup V] [PolynormableSpace 𝕜 V]
    [CompleteSpace V] {f : X → V} (hf : Continuous f)
    (hi : ∀ p : Seminorm 𝕜 V, Continuous p → Integrable (fun x ↦ p (f x)) μ) :
    ∃ v, HasWeakIntegral f μ v := by
  let _ : SemilatticeSup {p : Seminorm 𝕜 V // Continuous p} :=
    Subtype.semilatticeSup fun {p q} (hp : Continuous p) (hq : Continuous q) ↦ by
      simpa only [Seminorm.coe_sup, Pi.sup_def] using hp.sup hq
  have : Nonempty {p : Seminorm 𝕜 V // Continuous p} := ⟨⟨0, continuous_zero⟩⟩
  -- The approximations `u (p, k)` form a net, which is Cauchy by the Hahn–Banach theorem.
  choose u hu using fun m : {p : Seminorm 𝕜 V // Continuous p} × ℕ ↦
    exists_forall_norm_apply_sub_integral_le m.1.val
      (fun y ↦ m.1.property.comp (hf.sub continuous_const)) (hi _ m.1.property)
      (Nat.one_div_pos_of_nat (α := ℝ) (n := m.2))
  have hu' {p : {p : Seminorm 𝕜 V // Continuous p}} {k : ℕ} {ℓ : V →ₗ[𝕜] 𝕜}
      (hℓ : ∀ y, ‖ℓ y‖ ≤ p.val y) {m} (hm : (p, k) ≤ m) :
      ‖ℓ (u m) - ∫ x, ℓ (f x) ∂μ‖ ≤ 1 / ((k : ℝ) + 1) :=
    (hu m ℓ fun y ↦ (hℓ y).trans (hm.1 y)).trans (Nat.one_div_le_one_div hm.2)
  have hcauchy : CauchySeq u := by
    refine (PolynormableSpace.withSeminorms 𝕜 V).cauchySeq_iff.2 fun p ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨(p, k), fun m hm n hn ↦ ?_⟩
    obtain ⟨ℓ, hℓp, hle⟩ := p.val.exists_dual_apply_eq_and_norm_le (u m - u n)
    calc p.val (u m - u n) = ‖ℓ (u m - u n)‖ := by
          rw [hℓp, RCLike.norm_ofReal, abs_of_nonneg (apply_nonneg p.val _)]
      _ ≤ ‖ℓ (u m) - ∫ x, ℓ (f x) ∂μ‖ + ‖ℓ (u n) - ∫ x, ℓ (f x) ∂μ‖ := by
          rw [map_sub, ← sub_sub_sub_cancel_right]
          exact norm_sub_le _ _
      _ < ε := by linarith [hu' hle hm, hu' hle hn]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨v, (hasWeakIntegral_iff_forall_strongDual 𝕜).2 fun ℓ ↦ ?_⟩
  have hℓ : Continuous ℓ.toLinearMap.toSeminorm := by
    simpa only [LinearMap.coe_toSeminorm, ContinuousLinearMap.coe_coe] using ℓ.continuous.norm
  refine ⟨(integrable_norm_iff (ℓ.continuous.comp hf).aestronglyMeasurable).1
    (by simpa using hi _ hℓ), tendsto_nhds_unique ?_ ((ℓ.continuous.tendsto v).comp hv)⟩
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨(⟨_, hℓ⟩, k), fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hu' (ℓ := ℓ.toLinearMap) (fun y ↦ LinearMap.toSeminorm_apply.ge) hm).trans_lt hk

end TauCeti
