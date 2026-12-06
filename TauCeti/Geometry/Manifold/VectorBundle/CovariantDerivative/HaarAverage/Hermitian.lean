/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence

/-!
# Invariant Hermitian connections by Haar averaging

Let a group `G` act on a manifold `B` and on a real vector bundle `E → B` by fibrewise linear
isomorphisms `Φ g y : E (g⁻¹ • y) ≃L E y` (`TauCeti.LinearBundleAction`), moving a connection `∇`
to `g • ∇` (`TauCeti.LinearBundleAction.mapCovariantDerivative`). For a compact Lie group the Haar
average `∇^G` of `∇` is a smooth invariant connection
(`TauCeti.LinearBundleAction.averageCovariantDerivative`). This file shows that averaging keeps the
two compatibilities that make a connection Hermitian.

* **Metric compatibility.** If `E` carries a fibre metric preserved by the action and `∇` is
  metric, then every moved connection `g • ∇` is metric
  (`TauCeti.LinearBundleAction.isMetricCompatible_mapCovariantDerivative`), and so is the average
  `∇^G` (`TauCeti.LinearBundleAction.isMetricCompatible_averageCovariantDerivative`).
* **Compatibility with an endomorphism field.** If `J` is a field of endomorphisms of the fibres
  commuting with the action, and `∇ (J σ) = J ∇ σ` on differentiable sections, then the same holds
  for every `g • ∇` (`TauCeti.LinearBundleAction.mapCovariantDerivative_apply_comm`) and, when `J`
  is differentiable, for `∇^G`
  (`TauCeti.LinearBundleAction.averageCovariantDerivative_apply_comm`). For a complex structure
  `J`, multiplication by `i` on a complex vector bundle, this says that the average of a
  complex-linear connection over a complex-linear action is complex linear.

Together with the existence of smooth metric connections
(`CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible`) and the
complex-linear part of a connection (`CovariantDerivative.complexLinearPart`), this gives smooth
invariant Hermitian connections
(`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_isMetricCompatible_smul_section`):
a smooth action of a compact Lie group on a smooth vector bundle, preserving a smooth fibre metric
and an orthogonal complex structure `J`, preserves a smooth connection which is metric and for
which `J` is parallel. Such connections are the input for an invariant connection Laplacian
`1 + ∇*∇` on a Hermitian bundle with a compact group action.

## The arguments

For the moved connection, `(g • ∇) σ y = Φ g y ∘ ∇ σ' (g⁻¹ • y) ∘ d(g⁻¹ •)_y`, where `σ'` is `σ`
moved back by `g`. Since `Φ g y` is an isometry, the metric defect of `g • ∇` on `σ`, `τ` at `y` is
that of `∇` on `σ'`, `τ'` at `g⁻¹ • y`, once `⟪σ', τ'⟫` is recognized as `⟪σ, τ⟫` composed with the
action of `g` on `B`, by the chain rule. Similarly, moving back commutes with `J`.

For the average, `∇^G = ∇ + ∫ (g • ∇ - ∇) dμ(g)`. Relative to the metric connection `∇`, a
connection is metric exactly when its difference from `∇` is skew-adjoint
(`CovariantDerivative.isMetricCompatible_iff_inner_difference_add_inner_difference_eq_zero`); each
`g • ∇ - ∇` is, and the integral of skew-adjoint endomorphisms is skew-adjoint. In the same way
each `g • ∇ - ∇` commutes with `J`, since `g • ∇` and `∇` do, and so does their integral.

## Main results

* `TauCeti.LinearBundleAction.isMetricCompatible_mapCovariantDerivative`,
  `TauCeti.LinearBundleAction.isMetricCompatible_averageCovariantDerivative`: moving and averaging
  a metric connection by an isometric action give metric connections.
* `TauCeti.LinearBundleAction.mapCovariantDerivative_apply_comm`,
  `TauCeti.LinearBundleAction.averageCovariantDerivative_apply_comm`: moving and averaging preserve
  commutation with an endomorphism field commuting with the action.
* `TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_isMetricCompatible_smul_section`:
  smooth invariant Hermitian connections exist.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §11 (invariant connections), and Vol. II, Chapter IX, §3 (almost complex
  connections).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §6 (`G`-invariant metrics and operators, obtained by averaging over a compact group).
-/

public section

open Bundle MeasureTheory FiberBundle
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

namespace LinearBundleAction

/-! ### Moved connections -/

section Moved

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G B] (Φ : LinearBundleAction 𝕜 F E G)
  (hΦ : ∀ g : G, MDifferentiable (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F))
    fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))
  {J : ∀ x, E x →L[𝕜] E x}

include hΦ

/-- **Moving a connection keeps it compatible with an endomorphism field commuting with the
action.** Let `J` be a field of endomorphisms of the fibres commuting with the action,
`Φ g y ∘ J = J ∘ Φ g y`. If `∇ (J σ) = J ∇ σ` on sections differentiable at the point, then the same
holds for the moved connection `g • ∇`. -/
theorem mapCovariantDerivative_apply_comm
    (hΦJ : ∀ (g : G) (y : B) (u : E (g⁻¹ • y)), Φ g y (J (g⁻¹ • y) u) = J y (Φ g y u))
    {cov : CovariantDerivative IB F E}
    (hcov : ∀ {σ : ∀ x, E x} {x : B}, MDiffAt (T% σ) x → ∀ v : TangentSpace IB x,
      cov (fun z ↦ J z (σ z)) x v = J x (cov σ x v))
    (g : G) {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.mapCovariantDerivative hΦ g cov (fun z ↦ J z (σ z)) y v =
      J y (Φ.mapCovariantDerivative hΦ g cov σ y v) := by
  -- Moving `J σ` back by `g` is applying `J` to `σ` moved back by `g`.
  have hsec : (fun z ↦ Φ g⁻¹ z ((fun w ↦ J w (σ w)) (g⁻¹⁻¹ • z))) =
      fun z ↦ J z (Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))) :=
    funext fun z ↦ hΦJ g⁻¹ z _
  rw [mapCovariantDerivative_apply, mapCovariantDerivative_apply, hsec,
    hcov (Φ.mdifferentiableAt_inv_smul_section hΦ g hσ), hΦJ]

end Moved

section MovedMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle 1 F E IB] [IsContMDiffRiemannianBundle IB 1 F E]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
  (hΦ : ∀ g : G, MDifferentiable (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F))
    fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd))

include hΦ

/-- **Moving a metric connection by an isometric action gives a metric connection.** If the action
preserves the fibre metric, `⟪Φ g y u, Φ g y w⟫ = ⟪u, w⟫`, and `∇` is metric, then so is the moved
connection `g • ∇`. -/
theorem isMetricCompatible_mapCovariantDerivative
    (hiso : ∀ (g : G) (y : B) (u w : E (g⁻¹ • y)),
      inner ℝ (Φ g y u) (Φ g y w) = inner ℝ u w)
    {cov : CovariantDerivative IB F E} (hcov : cov.IsMetricCompatible) (g : G) :
    (Φ.mapCovariantDerivative hΦ g cov).IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro y X σ τ _ hσ hτ
  -- The sections moved back by `g`, and the tangent vector moved back.
  set σ' : ∀ x, E x := fun z ↦ Φ g⁻¹ z (σ (g⁻¹⁻¹ • z))
  set τ' : ∀ x, E x := fun z ↦ Φ g⁻¹ z (τ (g⁻¹⁻¹ • z))
  set w : TangentSpace IB (g⁻¹ • y) := mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y (X y)
  have hσ' : MDiffAt (T% σ') (g⁻¹ • y) := Φ.mdifferentiableAt_inv_smul_section hΦ g hσ
  have hτ' : MDiffAt (T% τ') (g⁻¹ • y) := Φ.mdifferentiableAt_inv_smul_section hΦ g hτ
  -- `∇` is metric at `g⁻¹ • y`, in the direction `w`.
  have key := hcov.mvfderiv_inner_eq (fun _ ↦ w) hσ' hτ'
  -- The inner product of the moved-back sections is that of `σ` and `τ` moved back.
  have hinner : (fun z ↦ inner ℝ (σ' z) (τ' z)) =
      (fun z ↦ inner ℝ (σ z) (τ z)) ∘ fun z : B ↦ g⁻¹⁻¹ • z :=
    funext fun z ↦ hiso g⁻¹ z _ _
  have hbase : MDifferentiable IB IB fun z : B ↦ g⁻¹ • z := Φ.mdifferentiable_inv_smul (hΦ g)
  have hbase' : MDifferentiable IB IB fun z : B ↦ g⁻¹⁻¹ • z := by
    simpa only [inv_inv] using Φ.mdifferentiable_inv_smul (hΦ g⁻¹)
  have hf : MDiffAt (fun z ↦ inner ℝ (σ z) (τ z)) (g⁻¹⁻¹ • g⁻¹ • y) := by
    rw [inv_inv, smul_inv_smul]
    exact hσ.inner_bundle hτ
  -- The chain rule: moving back and then forward is the identity.
  have hchain : mvfderiv IB (fun z ↦ inner ℝ (σ' z) (τ' z)) (g⁻¹ • y) w =
      mvfderiv IB (fun z ↦ inner ℝ (σ z) (τ z)) y (X y) := by
    have hcomp : ((fun z ↦ inner ℝ (σ z) (τ z)) ∘ fun z : B ↦ g⁻¹⁻¹ • z) ∘
        (fun z : B ↦ g⁻¹ • z) = fun z ↦ inner ℝ (σ z) (τ z) :=
      funext fun z ↦ by rw [Function.comp_apply, Function.comp_apply, inv_inv, smul_inv_smul]
    rw [hinner, ← mvfderiv_comp_apply y (hf.comp _ (hbase' _)) (hbase y), hcomp]
  -- `τ` is `τ'` moved forward by `g`, and `Φ g y` is an isometry.
  have hτy : τ y = Φ g y (τ' (g⁻¹ • y)) := (Φ.map_map_inv g τ y).symm
  have hσy : σ y = Φ g y (σ' (g⁻¹ • y)) := (Φ.map_map_inv g σ y).symm
  beta_reduce at key ⊢
  rw [← hchain, key, mapCovariantDerivative_apply, mapCovariantDerivative_apply, hτy, hσy, hiso,
    hiso]

end MovedMetric

/-! ### The Haar average -/

section Average

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E IB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
  (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
    fun q : G × TotalSpace F E ↦
      TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
  (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (μ : Measure G)

include hΦ

/-- **The Haar average of a metric connection over an isometric action is metric.** Let a compact
Lie group act smoothly on `E`, preserving the fibre metric, `⟪Φ g y u, Φ g y w⟫ = ⟪u, w⟫`. For a
smooth metric connection `∇` and a finite measure `μ`, the Haar average `∇^G` is metric. -/
theorem isMetricCompatible_averageCovariantDerivative [IsContMDiffRiemannianBundle IB 1 F E]
    [IsFiniteMeasure μ]
    (hiso : ∀ (g : G) (y : B) (u w : E (g⁻¹ • y)),
      inner ℝ (Φ g y u) (Φ g y w) = inner ℝ u w)
    (hcov : cov.IsMetricCompatible) :
    (Φ.averageCovariantDerivative hΦ cov μ).IsMetricCompatible := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)
  refine (CovariantDerivative.isMetricCompatible_iff_inner_difference_add_inner_difference_eq_zero
    hcov).2 fun x X u w ↦ ?_
  -- The difference of `∇^G` from `∇` is the integral of the differences of the `g • ∇`.
  have hdiff (u : E x) : (Φ.averageCovariantDerivative hΦ cov μ).difference cov x u X =
      ∫ g, (Φ.mapCovariantDerivative hΦ' g cov).difference cov x u X ∂μ := by
    rw [CovariantDerivative.difference_apply_eq_extend, sub_apply,
      Φ.averageCovariantDerivative_apply_eq_add, extend_apply_self]
    abel
  have hint (u : E x) :
      Integrable (fun g ↦ (Φ.mapCovariantDerivative hΦ' g cov).difference cov x u X) μ :=
    (Φ.continuous_mapCovariantDerivative_difference_apply hΦ cov x u
      X).integrable_of_hasCompactSupport (.of_compactSpace _)
  have := VectorBundle.finiteDimensional ℝ F E x
  -- Each difference `g • ∇ - ∇` is skew-adjoint, and so is their integral.
  rw [hdiff, hdiff, real_inner_comm w, ← integral_inner (hint u), ← integral_inner (hint w),
    ← integral_add ((hint u).const_inner w) ((hint w).const_inner u)]
  refine integral_eq_zero_of_ae (.of_forall fun g ↦ ?_)
  have h := (Φ.isMetricCompatible_mapCovariantDerivative hΦ' hiso hcov
    g).inner_difference_add_inner_difference_eq_zero hcov x X u w
  rw [real_inner_comm] at h
  exact h

/-- **The Haar average keeps compatibility with an endomorphism field commuting with the
action.** Let a compact Lie group act smoothly on `E`, and let `J` be a differentiable field of
endomorphisms of the fibres commuting with the action, `Φ g y ∘ J = J ∘ Φ g y`. If a smooth
connection `∇` satisfies `∇ (J σ) = J ∇ σ` on sections differentiable at the point, then so does
its Haar average `∇^G` for a finite measure `μ`. For a complex structure `J` this says that
the average of a complex-linear connection over a complex-linear action is complex linear. -/
theorem averageCovariantDerivative_apply_comm [IsFiniteMeasure μ] {J : ∀ x, E x →L[ℝ] E x}
    (hJ : ∀ x, MDiffAt (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ E z →L[ℝ] E z) y (J y)) x)
    (hΦJ : ∀ (g : G) (y : B) (u : E (g⁻¹ • y)), Φ g y (J (g⁻¹ • y) u) = J y (Φ g y u))
    (hcov : ∀ {σ : ∀ x, E x} {x : B}, MDiffAt (T% σ) x → ∀ v : TangentSpace IB x,
      cov (fun z ↦ J z (σ z)) x v = J x (cov σ x v))
    {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.averageCovariantDerivative hΦ cov μ (fun z ↦ J z (σ z)) y v =
      J y (Φ.averageCovariantDerivative hΦ cov μ σ y v) := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)
  have := VectorBundle.finiteDimensional ℝ F E y
  have hJσ : MDiffAt (T% fun z ↦ J z (σ z)) y := (hJ y).clm_bundle_apply hσ
  -- Each difference `g • ∇ - ∇` commutes with `J`, since both connections do.
  have hdiff (g : G) :
      (Φ.mapCovariantDerivative hΦ' g cov).difference cov y (J y (σ y)) v =
        J y ((Φ.mapCovariantDerivative hΦ' g cov).difference cov y (σ y) v) := by
    have h₁ := congrArg (· v)
      (CovariantDerivative.difference_apply (Φ.mapCovariantDerivative hΦ' g cov) cov hJσ)
    have h₂ := congrArg (· v)
      (CovariantDerivative.difference_apply (Φ.mapCovariantDerivative hΦ' g cov) cov hσ)
    simp only [sub_apply] at h₁ h₂
    rw [h₁, h₂, Φ.mapCovariantDerivative_apply_comm hΦ' hΦJ hcov g hσ, hcov hσ, map_sub]
  rw [Φ.averageCovariantDerivative_apply_eq_add, Φ.averageCovariantDerivative_apply_eq_add,
    hcov hσ, map_add]
  simp_rw [hdiff]
  rw [(J y).integral_comp_comm ((Φ.continuous_mapCovariantDerivative_difference_apply hΦ cov y
    (σ y) v).integrable_of_hasCompactSupport (.of_compactSpace _))]

end Average

/-- **Smooth invariant Hermitian connections exist.** Let a compact Lie group `G` act smoothly on a
smooth real vector bundle `E` of finite rank over a σ-compact Hausdorff manifold modelled on a
finite-dimensional space, by fibrewise linear maps preserving a smooth fibre metric. Let `J` be a
smooth complex structure on `E`, `J² = -1`, which is orthogonal, `⟪J u, w⟫ = -⟪u, J w⟫`, and
commutes with the action. Then there is a smooth connection `∇` on `E` which is metric, for which
`J` is parallel, `∇ (J σ) = J ∇ σ` on sections differentiable at the point, and which is invariant
under the action: `∇ (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y` for `σ` differentiable at
`g⁻¹ • y`. It is the Haar average of the complex-linear part of any smooth metric connection. -/
theorem exists_contMDiffCovariantDerivative_isMetricCompatible_smul_section
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
    [SigmaCompactSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E IB] [IsContMDiffRiemannianBundle IB ∞ F E]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (hiso : ∀ (g : G) (y : B) (u w : E (g⁻¹ • y)),
      inner ℝ (Φ g y u) (Φ g y w) = inner ℝ u w)
    {J : ∀ x, E x →L[ℝ] E x}
    (hJ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ E y →L[ℝ] E y) x (J x)))
    (hJ2 : ∀ y, (J y).comp (J y) = -ContinuousLinearMap.id ℝ (E y))
    (hskew : ∀ y (u w : E y), inner ℝ (J y u) w = -inner ℝ u (J y w))
    (hΦJ : ∀ (g : G) (y : B) (u : E (g⁻¹ • y)), Φ g y (J (g⁻¹ • y) u) = J y (Φ g y u)) :
    ∃ cov : CovariantDerivative IB F E, CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      cov.IsMetricCompatible ∧
      (∀ {σ : ∀ x, E x} {x : B}, MDiffAt (T% σ) x → ∀ v : TangentSpace IB x,
        cov (fun z ↦ J z (σ z)) x v = J x (cov σ x v)) ∧
      ∀ (g : G) {σ : ∀ x, E x} {y : B}, MDiffAt (T% σ) (g⁻¹ • y) →
        cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
          (Φ g y : E (g⁻¹ • y) →L[ℝ] E y) ∘L cov σ (g⁻¹ • y) ∘L
            mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  have hJd (x : B) := (hJ x).mdifferentiableAt (by simp)
  -- A smooth metric connection, made complex linear by taking its complex-linear part.
  obtain ⟨cov₀, hcov₀, hmet₀⟩ :=
    CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible
      (I := IB) (F := F) (V := E) (n := ⊤) (k := ∞) (by simp)
  set cov := cov₀.complexLinearPart J
  have hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    CovariantDerivative.contMDiffCovariantDerivative_complexLinearPart hJ
  have hmet : cov.IsMetricCompatible := hmet₀.complexLinearPart hJd hJ2 hskew
  have hcomm {σ : ∀ x, E x} {x : B} (hσ : MDiffAt (T% σ) x) (v : TangentSpace IB x) :
      cov (fun z ↦ J z (σ z)) x v = J x (cov σ x v) :=
    CovariantDerivative.complexLinearPart_apply_comm (hJd x) hJ2 hσ v
  -- Its Haar average for the normalized Haar measure.
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ := Measure.haarMeasure_self (G := G) (K₀ := ⊤)
  rw [TopologicalSpace.PositiveCompacts.coe_top] at hμ
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  exact ⟨Φ.averageCovariantDerivative hΦ cov μ,
    Φ.contMDiffCovariantDerivative_averageCovariantDerivative hΦ cov μ,
    Φ.isMetricCompatible_averageCovariantDerivative hΦ cov μ hiso hmet,
    fun hσ v ↦ Φ.averageCovariantDerivative_apply_comm hΦ cov μ hJd hΦJ hcomm hσ v,
    fun g _ _ hσ ↦ Φ.averageCovariantDerivative_smul_section hΦ cov μ g hσ⟩

end LinearBundleAction

end TauCeti
