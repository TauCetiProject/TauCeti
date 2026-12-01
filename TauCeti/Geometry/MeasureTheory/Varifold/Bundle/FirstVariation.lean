/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Convergence
import TauCeti.Analysis.InnerProductSpace.Trace.Projection
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.GrassmannBundle.Degenerate
import TauCeti.Topology.VectorBundle.Hom

/-!
# Tangential divergence and weak first variation on a Riemannian manifold

At a tangent plane represented by its orthogonal projector `P`, the tangential divergence
of a vector field `X` is the trace of `P ∘ ∇X`, where `∇` is the Levi-Civita connection.
For compactly supported `C¹` fields this gives a compactly supported continuous test on the
Grassmann bundle. Its integral against a varifold is the weak first variation.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §39.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
open scoped CompactlySupported ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

local notation "G" => grassmannBundle E (TangentSpace I : M → Type _)

/-- The tangential divergence of an ambient vector field at a point of the Grassmann bundle. -/
def tangentialDivergence (X : (x : M) → TangentSpace I x) (p : G k) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p.val.proj)
    (p.val.snd.comp (CovariantDerivative.leviCivitaConnection I M X p.val.proj)).toLinearMap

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
    change p.val.snd (A u) = _
    rw [hP]
    rfl
  rw [tangentialDivergence, hfactor, LinearMap.trace_comp_comm']
  exact LinearMap.trace_orthogonalProjectionOnto_comp_comp_subtype_eq_sum_inner A.toLinearMap W b

/-- The tangential divergence of a gradient is the trace of the Hessian along the plane. -/
theorem tangentialDivergence_mgradient_eq_sum_hessian {ι : Type*} [Fintype ι]
    (f : M → ℝ) (p : G k) (b : OrthonormalBasis ι ℝ p.val.snd.range) :
    tangentialDivergence I (Manifold.mgradient I f) p =
      ∑ i, Manifold.hessian I f p.val.proj (b i) (b i) := by
  rw [tangentialDivergence_eq_sum_inner I _ p b]
  simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm]

/-- The absolute tangential divergence is bounded by the plane dimension times the operator
norm of the covariant derivative. -/
theorem abs_tangentialDivergence_le (X : (x : M) → TangentSpace I x) (p : G k) :
    |tangentialDivergence I X p| ≤
      k * ‖CovariantDerivative.leviCivitaConnection I M X (proj p)‖ := by
  rw [← Real.norm_eq_abs, proj_apply]
  exact Euclidean.grassmannian.norm_trace_comp_le (mem_grassmannBundle.mp p.property) _

/-- The tangential divergence along a zero-dimensional plane is zero. -/
@[simp]
theorem tangentialDivergence_rank_zero (X : (x : M) → TangentSpace I x) (p : G 0) :
    tangentialDivergence I X p = 0 := by
  simpa using abs_tangentialDivergence_le I X p

/-- Tangential divergence along the full tangent space is Riemannian divergence. -/
theorem tangentialDivergence_finrank (X : (x : M) → TangentSpace I x)
    (p : G (Module.finrank ℝ E)) :
    tangentialDivergence I X p = Manifold.divergence I X (proj p) := by
  have hp : p.val.snd ∈ Euclidean.grassmannian ℝ (TangentSpace I p.val.proj)
      (Module.finrank ℝ (TangentSpace I p.val.proj)) := mem_grassmannBundle.mp p.property
  rw [Euclidean.grassmannian_finrank, mem_singleton_iff] at hp
  rw [tangentialDivergence, Manifold.divergence_def, proj_apply, hp]
  rfl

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

/-- In a tangent-bundle trivialization the tangential divergence is the trace of the product
of the coordinate projector and the coordinate covariant derivative. -/
theorem tangentialDivergence_eq_trace_inCoordinates
    (X : (x : M) → TangentSpace I x) (p : G k) {a : M}
    (hp : p.val.proj ∈ (trivializationAt E (TangentSpace I : M → Type _) a).baseSet) :
    tangentialDivergence I X p =
      TauCeti.traceCLM ℝ E
        ((ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
          a p.val.proj a p.val.proj p.val.snd).comp
          (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
            a p.val.proj a p.val.proj
            (CovariantDerivative.leviCivitaConnection I M X p.val.proj))) := by
  rw [← ContinuousLinearMap.inCoordinates_comp _ _ hp,
    ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hp,
    TauCeti.traceCLM_apply]
  let e := trivializationAt E (TangentSpace I : M → Type _) a
  exact (LinearMap.trace_conj' _ (e.continuousLinearEquivAt ℝ p.val.proj hp).toLinearEquiv).symm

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
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨hb, hcoord⟩ :=
    (continuousAt_hom_bundle (RingHom.id ℝ) _).mp (hPA.continuousAt (x := p))
  let e := trivializationAt E (TangentSpace I : M → Type _) p.val.proj
  refine ((TauCeti.traceCLM ℝ E).continuous.continuousAt.comp hcoord).congr_of_eventuallyEq ?_
  filter_upwards [hb.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) p.val.proj))]
    with q hq
  simp only [Function.comp_apply]
  rw [ContinuousLinearMap.inCoordinates_comp _ _ hq]
  exact tangentialDivergence_eq_trace_inCoordinates I X q hq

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
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))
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

/-- The weak first variation of a Riemannian varifold is the integral of tangential divergence. -/
def firstVariation (V : Measure (G k)) (X : (x : M) → TangentSpace I x) : ℝ :=
  ∫ p, tangentialDivergence I X p ∂V

/-- Tangential divergence of a compactly supported `C¹` field is integrable against a varifold
finite on compact sets. -/
theorem integrable_tangentialDivergence (V : Measure (G k)) [IsFiniteMeasureOnCompacts V]
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hXc : HasCompactSupport (β := E) X) :
    Integrable (tangentialDivergence I X) V :=
  (continuous_tangentialDivergence I hX).integrable_of_hasCompactSupport
    (hasCompactSupport_tangentialDivergence I hXc)

/-- Restriction to a set in the base restricts the integral to the planes above that set. -/
theorem firstVariation_restrict (V : Measure (G k)) (X : (x : M) → TangentSpace I x) (s : Set M) :
    firstVariation I (V.restrict (proj ⁻¹' s)) X =
      ∫ p in proj ⁻¹' s, tangentialDivergence I X p ∂V := by
  rw [firstVariation]

/-- A zero-dimensional Riemannian varifold has zero first variation. -/
@[simp]
theorem firstVariation_rank_zero (V : Measure (G 0)) (X : (x : M) → TangentSpace I x) :
    firstVariation I V X = 0 := by
  simp [firstVariation]

/-- In full dimension, weak first variation integrates ordinary divergence against the
varifold weight. -/
theorem firstVariation_finrank [MeasurableSpace M] [BorelSpace M]
    (V : Measure (G (Module.finrank ℝ E))) (X : (x : M) → TangentSpace I x) :
    firstVariation I V X = ∫ x, Manifold.divergence I X x ∂weight V := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := (TangentSpace I : M → Type _))
  simp_rw [firstVariation, tangentialDivergence_finrank]
  simpa only [coe_projHomeomorphFinrank, weight_def] using
    ((projHomeomorphFinrank E (TangentSpace I : M → Type _)).measurableEmbedding.integral_map
    (μ := V) (Manifold.divergence I X)).symm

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

/-- The vague limit of stationary Riemannian varifolds is stationary. -/
theorem isStationary_of_tendsto {V : ℕ → Measure (G k)} {W : Measure (G k)}
    (hVW : VarifoldTendsto V W) (hV : ∀ n, IsStationary I (V n)) :
    IsStationary I W := by
  intro X hX hXc
  have h := tendsto_firstVariation I hVW hX hXc
  symm
  simpa only [funext fun n ↦ hV n X hX hXc, tendsto_const_nhds_iff] using h

end TauCeti.grassmannBundle
