/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support.Tangent
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Convergence
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.GrassmannBundle.Degenerate

/-!
# Tangential divergence and weak first variation on a Riemannian manifold

At a tangent plane represented by its orthogonal projector `P`, the tangential divergence
of a vector field `X` is the trace of `P ∘ ∇X`, where `∇` is the Levi-Civita connection.
For compactly supported `C¹` fields this gives a compactly supported continuous test on the
Grassmann bundle. Its integral against a varifold is the weak first variation, a linear functional
on these fields for a varifold finite on compact sets
(`TauCeti.grassmannBundle.firstVariationₗ`). It is local: it
depends only on the part of the varifold over the support of the field
(`TauCeti.grassmannBundle.firstVariation_restrict`), and vanishes when that support has zero weight
(`TauCeti.grassmannBundle.firstVariation_eq_zero_of_weight_eq_zero`).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §39.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped CompactlySupported ContDiff InnerProductSpace Manifold NNReal Topology

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

/-- The tangential divergence of an ambient vector field at a point of the Grassmann bundle. -/
def tangentialDivergence (X : (x : M) → TangentSpace I x) (p : G k) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p.val.proj)
    (p.val.snd.comp (CovariantDerivative.leviCivitaConnection I M X p.val.proj)).toLinearMap

/-- Tangential divergence is the trace of the projected covariant derivative. -/
theorem tangentialDivergence_def (X : (x : M) → TangentSpace I x) (p : G k) :
    tangentialDivergence I X p = LinearMap.trace ℝ (TangentSpace I p.val.proj)
      (p.val.snd.comp (CovariantDerivative.leviCivitaConnection I M X p.val.proj)).toLinearMap :=
  (rfl)

/-- Tangential divergence is the sum of the diagonal covariant derivatives in any
orthonormal basis of the tangent plane. -/
theorem tangentialDivergence_eq_sum_inner {ι : Type*} [Fintype ι]
    (X : (x : M) → TangentSpace I x) (p : G k)
    (b : OrthonormalBasis ι ℝ p.val.snd.range) :
    tangentialDivergence I X p =
      ∑ i, ⟪(b i : TangentSpace I p.val.proj),
        CovariantDerivative.leviCivitaConnection I M X p.val.proj (b i)⟫_ℝ := by
  let W := p.val.snd.range
  let A := CovariantDerivative.leviCivitaConnection I M X p.val.proj
  obtain ⟨_, hP⟩ := Euclidean.grassmannian.eq_starProjection_range
    (mem_grassmannBundle.mp p.property)
  have hfactor : (p.val.snd.comp A).toLinearMap =
      W.subtype ∘ₗ ((W.orthogonalProjectionOnto : TangentSpace I p.val.proj →ₗ[ℝ] W)
        ∘ₗ A.toLinearMap) := by
    ext u
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, LinearMap.comp_apply]
    rw [hP]
    exact Submodule.starProjection_apply W (A u)
  rw [tangentialDivergence, hfactor, LinearMap.trace_comp_comm']
  exact LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner A.toLinearMap W b

/-- The tangential divergence of a gradient is the trace of the Hessian along the plane. -/
theorem tangentialDivergence_mgradient_eq_sum_hessian {ι : Type*} [Fintype ι]
    (f : M → ℝ) (p : G k) (b : OrthonormalBasis ι ℝ p.val.snd.range) :
    tangentialDivergence I (Manifold.mgradient I f) p =
      ∑ i, Manifold.hessian I f p.val.proj (b i) (b i) := by
  rw [tangentialDivergence_eq_sum_inner I _ p b]
  simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm]

/-- If the Hessian of `f` is at least `c` times the metric on a `k`-plane, then the tangential
divergence of the gradient of `f` along that plane is at least `k c`. -/
theorem mul_le_tangentialDivergence_mgradient {f : M → ℝ} {p : G k} {c : ℝ}
    (h : ∀ v ∈ p.val.snd.range, c * ‖v‖ ^ 2 ≤ Manifold.hessian I f p.val.proj v v) :
    k * c ≤ tangentialDivergence I (Manifold.mgradient I f) p := by
  have hrank : Module.finrank ℝ p.val.snd.range = k :=
    Euclidean.grassmannian.finrank_range (mem_grassmannBundle.mp p.property)
  let b := stdOrthonormalBasis ℝ p.val.snd.range
  have hnorm (i) : ‖(b i : TangentSpace I p.val.proj)‖ = 1 := b.orthonormal.1 i
  rw [tangentialDivergence_mgradient_eq_sum_hessian I f p b]
  calc k * c = ∑ i, c * ‖(b i : TangentSpace I p.val.proj)‖ ^ 2 := by simp [hnorm, hrank]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ h _ (b i).property

/-- The absolute tangential divergence is bounded by the plane dimension times the operator
norm of the covariant derivative. -/
theorem abs_tangentialDivergence_le (X : (x : M) → TangentSpace I x) (p : G k) :
    |tangentialDivergence I X p| ≤
      k * ‖CovariantDerivative.leviCivitaConnection I M X (proj p)‖ := by
  rw [← Real.norm_eq_abs, proj_apply]
  exact Euclidean.grassmannian.norm_trace_comp_le (mem_grassmannBundle.mp p.property) _

/-- The tangential divergence along a zero-dimensional plane is zero. -/
@[simp]
theorem tangentialDivergence_zero_dim (X : (x : M) → TangentSpace I x) (p : G 0) :
    tangentialDivergence I X p = 0 := by
  simpa using abs_tangentialDivergence_le I X p

/-- Tangential divergence along the full tangent space is Riemannian divergence. -/
theorem tangentialDivergence_finrank (X : (x : M) → TangentSpace I x)
    (p : G (Module.finrank ℝ E)) :
    tangentialDivergence I X p = Manifold.divergence I X (proj p) := by
  have hp : p.val.snd ∈ Euclidean.grassmannian ℝ (TangentSpace I p.val.proj)
      (Module.finrank ℝ (TangentSpace I p.val.proj)) := mem_grassmannBundle.mp p.property
  rw [Euclidean.grassmannian_finrank, mem_singleton_iff] at hp
  rw [tangentialDivergence, Manifold.divergence_def, proj_apply, hp,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- A zero ambient field has zero tangential divergence. -/
@[simp]
theorem tangentialDivergence_zero (p : G k) :
    tangentialDivergence I (0 : (x : M) → TangentSpace I x) p = 0 := by
  simp [tangentialDivergence]

/-- Tangential divergence is additive at a point where both vector fields are differentiable. -/
theorem tangentialDivergence_add {X Y : (x : M) → TangentSpace I x} (p : G k)
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (proj p))
    (hY : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) (proj p)) :
    tangentialDivergence I (X + Y) p =
      tangentialDivergence I X p + tangentialDivergence I Y p := by
  rw [proj_apply] at hX hY
  simp only [tangentialDivergence,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hX hY,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]

/-- Tangential divergence commutes with constant scalar multiplication at a point of
differentiability of the vector field. -/
@[simp]
theorem tangentialDivergence_const_smul (c : ℝ) {X : (x : M) → TangentSpace I x} (p : G k)
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (proj p)) :
    tangentialDivergence I (c • X) p = c * tangentialDivergence I X p := by
  rw [proj_apply] at hX
  simp only [tangentialDivergence,
    (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hX,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

/-- Tangential divergence commutes with negation at a point of differentiability. -/
@[simp]
theorem tangentialDivergence_neg {X : (x : M) → TangentSpace I x} (p : G k)
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (proj p)) :
    tangentialDivergence I (-X) p = -tangentialDivergence I X p := by
  simpa only [neg_one_smul, neg_one_mul] using tangentialDivergence_const_smul I (-1) p hX

/-- Tangential divergence preserves subtraction at a point where both fields are differentiable. -/
theorem tangentialDivergence_sub {X Y : (x : M) → TangentSpace I x} (p : G k)
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (proj p))
    (hY : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) (proj p)) :
    tangentialDivergence I (X - Y) p =
      tangentialDivergence I X p - tangentialDivergence I Y p := by
  rw [sub_eq_add_neg, tangentialDivergence_add I p hX (mdifferentiableAt_neg_section hY),
    tangentialDivergence_neg I p hY, sub_eq_add_neg]

/-- The product rule for tangential divergence projects the vector field in the scalar
derivative term. -/
theorem tangentialDivergence_smul_function {f : M → ℝ} {X : (x : M) → TangentSpace I x}
    (p : G k) (hf : MDifferentiableAt I 𝓘(ℝ) f (proj p))
    (hX : MDifferentiableAt I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) (proj p)) :
    tangentialDivergence I (f • X) p =
      f (proj p) * tangentialDivergence I X p +
        mvfderiv I f p.val.proj (p.val.snd (X p.val.proj)) := by
  rw [proj_apply] at hf hX ⊢
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hrankOne :
      (p.val.snd.comp ((mvfderiv I f p.val.proj).smulRight (X p.val.proj))).toLinearMap =
        (mvfderiv I f p.val.proj).toLinearMap.smulRight (p.val.snd (X p.val.proj)) := by
    ext u
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply]
    exact map_smul (p.val.snd : TangentSpace I p.val.proj →ₗ[ℝ] TangentSpace I p.val.proj) _ _
  simp only [tangentialDivergence, hcov.leibniz hX hf, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, hrankOne, LinearMap.trace_smulRight,
    smul_eq_mul, ContinuousLinearMap.coe_coe]

/-- The tangential divergence of a continuously differentiable vector field is continuous on the
Grassmann bundle. -/
theorem continuous_tangentialDivergence {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    Continuous (tangentialDivergence (k := k) I X) := by
  let A (x : M) := CovariantDerivative.leviCivitaConnection I M X x
  have hA : Continuous (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x)) := by
    simpa [A] using
      (CovariantDerivative.contMDiffOn_leviCivitaConnection (n := 0) (m := 2) (k := 1)
        isOpen_univ (by simp) (by simp) (by simpa using hX.contMDiffOn)).continuousOn
  have hP : Continuous (fun p : G k ↦ p.val) := continuous_subtypeVal
  have hp : Continuous (fun p : G k ↦ p.val.proj) :=
    (FiberBundle.continuous_proj (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)).comp hP
  have hPA : Continuous (fun p : G k ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.val.proj (p.val.snd.comp (A p.val.proj))) :=
    hP.clm_bundle_comp (hA.comp hp)
  have htrace : Continuous (fun q : TotalSpace (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
        LinearMap.trace ℝ (TangentSpace I q.proj) q.snd.toLinearMap) :=
    (contMDiff_id (I := I.prod 𝓘(ℝ, E →L[ℝ] E)) (n := 0)).trace_clm_bundle.continuous
  exact htrace.comp hPA

/-- Tangential divergence vanishes over points outside the support of the vector field. -/
theorem tangentialDivergence_eq_zero_of_notMem_tsupport {X : (x : M) → TangentSpace I x} (p : G k)
    (hp : proj p ∉ tsupport (α := E) X) :
    tangentialDivergence I X p = 0 := by
  rw [proj_apply] at hp
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
  simp [tangentialDivergence, hcov.apply_eq_zero_of_notMem_closure hp]

/-- The tangential divergence of a compactly supported vector field has compact support. -/
theorem hasCompactSupport_tangentialDivergence {X : (x : M) → TangentSpace I x}
    (hX : HasCompactSupport (β := E) X) :
    HasCompactSupport (tangentialDivergence (k := k) I X) := by
  exact HasCompactSupport.intro'
    ((isProperMap_proj E (TangentSpace I) k).isCompact_preimage hX)
    (isClosed_closure.preimage continuous_proj)
    fun p hp ↦ tangentialDivergence_eq_zero_of_notMem_tsupport I p hp

/-- Tangential divergence regarded as a compactly supported continuous test. -/
def tangentialDivergenceCc {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) : C_c(G k, ℝ) where
  toFun := tangentialDivergence I X
  continuous_toFun := continuous_tangentialDivergence I hX
  hasCompactSupport' := hasCompactSupport_tangentialDivergence I hXc

/-- The compactly supported test has tangential divergence as its underlying function. -/
@[simp]
theorem coe_tangentialDivergenceCc {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    ⇑(tangentialDivergenceCc (k := k) I hX hXc) = tangentialDivergence I X :=
  (rfl)

/-- The weak first variation of a Riemannian varifold is the integral of tangential divergence. -/
def firstVariation (V : Measure (G k)) (X : (x : M) → TangentSpace I x) : ℝ :=
  ∫ p, tangentialDivergence I X p ∂V

/-- First variation is evaluated by integrating tangential divergence. -/
theorem firstVariation_def (V : Measure (G k)) (X : (x : M) → TangentSpace I x) :
    firstVariation I V X = ∫ p, tangentialDivergence I X p ∂V :=
  (rfl)

/-- The zero field has zero first variation. -/
@[simp]
theorem firstVariation_zero (V : Measure (G k)) :
    firstVariation I V (0 : (x : M) → TangentSpace I x) = 0 := by
  simp [firstVariation]

/-- The zero measure has zero first variation. -/
@[simp]
theorem firstVariation_zero_measure (X : (x : M) → TangentSpace I x) :
    firstVariation I (0 : Measure (G k)) X = 0 := by
  simp [firstVariation]

/-- First variation is homogeneous in a differentiable ambient field. -/
theorem firstVariation_const_smul (V : Measure (G k)) (c : ℝ)
    {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiable I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    firstVariation I V (c • X) = c * firstVariation I V X := by
  simp_rw [firstVariation, tangentialDivergence_const_smul I c _ (hX _)]
  exact integral_const_mul c _

/-- First variation commutes with negation of a differentiable ambient field. -/
@[simp]
theorem firstVariation_neg (V : Measure (G k)) {X : (x : M) → TangentSpace I x}
    (hX : MDifferentiable I I.tangent (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    firstVariation I V (-X) = -firstVariation I V X := by
  simpa only [neg_one_smul, neg_one_mul] using firstVariation_const_smul I V (-1) hX

/-- First variation is homogeneous in the measure under nonnegative scaling. -/
theorem firstVariation_smul_measure (V : Measure (G k)) (c : ℝ≥0)
    (X : (x : M) → TangentSpace I x) :
    firstVariation I (c • V) X = c • firstVariation I V X := by
  simp only [firstVariation, integral_smul_nnreal_measure]

/-- Tangential divergence of a compactly supported `C¹` field is integrable against a varifold
finite on compact sets. -/
theorem integrable_tangentialDivergence (V : Measure (G k)) [IsFiniteMeasureOnCompacts V]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    Integrable (tangentialDivergence I X) V :=
  (continuous_tangentialDivergence I hX).integrable_of_hasCompactSupport
    (hasCompactSupport_tangentialDivergence I hXc)

/-- A zero-dimensional Riemannian varifold has zero first variation. -/
@[simp]
theorem firstVariation_zero_dim (V : Measure (G 0)) (X : (x : M) → TangentSpace I x) :
    firstVariation I V X = 0 := by
  simp [firstVariation]

/-- In full dimension, weak first variation integrates ordinary divergence against the
varifold weight. -/
theorem firstVariation_finrank [MeasurableSpace M] [BorelSpace M]
    (V : Measure (G (Module.finrank ℝ E))) (X : (x : M) → TangentSpace I x) :
    firstVariation I V X = ∫ x, Manifold.divergence I X x ∂weight V := by
  simp_rw [firstVariation, tangentialDivergence_finrank]
  simpa only [coe_projHomeomorphFinrank, weight_def] using
    ((projHomeomorphFinrank E (TangentSpace I : M → Type _)).measurableEmbedding.integral_map
    (μ := V) (Manifold.divergence I X)).symm

/-- The part `V⌞W` of `V` over `W` has the first variation of `V` at the fields supported in
`W`. -/
theorem firstVariation_restrict (V : Measure (G k)) {X : (x : M) → TangentSpace I x} {W : Set M}
    (hXW : tsupport (α := E) X ⊆ W) :
    firstVariation I (V.restrict (proj ⁻¹' W)) X = firstVariation I V X :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
    tangentialDivergence_eq_zero_of_notMem_tsupport I p fun h ↦ hp (mem_preimage.2 (hXW h))

/-- The first variation of a field supported in a set of zero weight is `0`. -/
theorem firstVariation_eq_zero_of_weight_eq_zero [MeasurableSpace M] [BorelSpace M]
    {V : Measure (G k)} {X : (x : M) → TangentSpace I x} {U : Set M} (h : weight V U = 0)
    (hXU : tsupport (α := E) X ⊆ U) : firstVariation I V X = 0 := by
  have hX0 := measure_mono_null hXU h
  rw [weight_apply (isClosed_tsupport (α := E) X).measurableSet] at hX0
  rw [← firstVariation_restrict I V (W := tsupport (α := E) X) subset_rfl,
    Measure.restrict_eq_zero.2 hX0, firstVariation_zero_measure]

/-- Weak first variation is additive in compactly supported `C¹` vector fields. -/
theorem firstVariation_add (V : Measure (G k)) [IsFiniteMeasureOnCompacts V]
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) (hYc : HasCompactSupport (β := E) Y) :
    firstVariation I V (X + Y) = firstVariation I V X + firstVariation I V Y := by
  simp_rw [firstVariation, tangentialDivergence_add I _
    (hX.mdifferentiable one_ne_zero _) (hY.mdifferentiable one_ne_zero _)]
  exact integral_add (integrable_tangentialDivergence I V hX hXc)
    (integrable_tangentialDivergence I V hY hYc)

/-- Weak first variation preserves subtraction of compactly supported `C¹` vector fields. -/
theorem firstVariation_sub (V : Measure (G k)) [IsFiniteMeasureOnCompacts V]
    {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) (hYc : HasCompactSupport (β := E) Y) :
    firstVariation I V (X - Y) = firstVariation I V X - firstVariation I V Y := by
  simp_rw [firstVariation, tangentialDivergence_sub I _
    (hX.mdifferentiable one_ne_zero _) (hY.mdifferentiable one_ne_zero _)]
  exact integral_sub (integrable_tangentialDivergence I V hX hXc)
    (integrable_tangentialDivergence I V hY hYc)

/-- The weak first variation of a varifold finite on compact sets, as a linear functional on the
compactly supported `C¹` sections of the tangent bundle. -/
def firstVariationₗ (V : Measure (G k)) [IsFiniteMeasureOnCompacts V] :
    ContMDiffSection.compactlySupported I E 1 (fun x : M ↦ TangentSpace I x) →ₗ[ℝ] ℝ where
  toFun X := firstVariation I V X
  map_add' X Y := firstVariation_add I V X.val.contMDiff Y.val.contMDiff
    (ContMDiffSection.hasCompactSupport_of_mem_compactlySupported X.property)
    (ContMDiffSection.hasCompactSupport_of_mem_compactlySupported Y.property)
  map_smul' c X := firstVariation_const_smul I V c
    (X.val.contMDiff.mdifferentiable one_ne_zero)

/-- The linear functional `TauCeti.grassmannBundle.firstVariationₗ` is the weak first variation. -/
@[simp]
theorem firstVariationₗ_apply (V : Measure (G k)) [IsFiniteMeasureOnCompacts V]
    (X : ContMDiffSection.compactlySupported I E 1 (fun x : M ↦ TangentSpace I x)) :
    firstVariationₗ I V X = firstVariation I V X :=
  (rfl)

/-- First variation against a compactly supported `C¹` vector field is additive in measures
finite on compact sets. -/
theorem firstVariation_add_measure (V W : Measure (G k))
    [IsFiniteMeasureOnCompacts V] [IsFiniteMeasureOnCompacts W]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    firstVariation I (V + W) X = firstVariation I V X + firstVariation I W X := by
  exact integral_add_measure (integrable_tangentialDivergence I V hX hXc)
    (integrable_tangentialDivergence I W hX hXc)

/-- First variations against compactly supported `C¹` vector fields converge under vague
convergence of Riemannian varifolds. -/
theorem tendsto_firstVariation {V : ℕ → Measure (G k)} {W : Measure (G k)}
    (hVW : VarifoldTendsto V W) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    Tendsto (fun n ↦ firstVariation I (V n) X) atTop (𝓝 (firstVariation I W X)) :=
  hVW.tendsto_integral (tangentialDivergenceCc I hX hXc)

/-- A Riemannian varifold is stationary if its first variation vanishes on all compactly
supported `C¹` vector fields. -/
def IsStationary (V : Measure (G k)) : Prop :=
  ∀ (X : (x : M) → TangentSpace I x),
    ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
    HasCompactSupport (β := E) X → firstVariation I V X = 0

/-- Stationarity means vanishing first variation on compactly supported `C¹` fields. -/
theorem isStationary_iff (V : Measure (G k)) :
    IsStationary I V ↔ ∀ (X : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
      HasCompactSupport (β := E) X → firstVariation I V X = 0 :=
  (Iff.rfl)

/-- A Riemannian varifold of zero-dimensional planes is stationary. -/
@[simp]
theorem isStationary_zero_dim (V : Measure (G 0)) : IsStationary I V := by
  intro X _ _
  simp

/-- The zero Riemannian varifold is stationary. -/
@[simp]
theorem isStationary_zero : IsStationary I (0 : Measure (G k)) := by
  intro X _ _
  simp

variable {I} in
/-- The sum of stationary varifolds is stationary. -/
theorem IsStationary.add {V W : Measure (G k)}
    (hV : IsStationary I V) (hW : IsStationary I W) : IsStationary I (V + W) := by
  intro X hX hXc
  by_cases h : Integrable (tangentialDivergence I X) (V + W)
  · simpa only [← firstVariation_def, hV X hX hXc, hW X hX hXc, add_zero] using
      integral_add_measure (integrable_add_measure.mp h).1 (integrable_add_measure.mp h).2
  · exact (firstVariation_def I (V + W) X).trans (integral_undef h)

variable {I} in
/-- Nonnegative multiples of stationary varifolds are stationary. -/
theorem IsStationary.smul {V : Measure (G k)} (hV : IsStationary I V) (c : ℝ≥0) :
    IsStationary I (c • V) := by
  intro X hX hXc
  rw [firstVariation_smul_measure, hV X hX hXc, smul_zero]

variable {I} in
/-- The vague limit of stationary Riemannian varifolds is stationary. -/
theorem IsStationary.of_varifoldTendsto {V : ℕ → Measure (G k)} {W : Measure (G k)}
    (hVW : VarifoldTendsto V W) (hV : ∀ n, IsStationary I (V n)) :
    IsStationary I W := by
  intro X hX hXc
  have h := tendsto_firstVariation I hVW hX hXc
  symm
  simpa only [funext fun n ↦ hV n X hX hXc, tendsto_const_nhds_iff] using h

end TauCeti.grassmannBundle
