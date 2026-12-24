/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Topology.VectorBundle.LinearAction.RestrictScalars

/-!
# Invariant Hermitian connections by Haar averaging

Let a group `G` act on a manifold `B` and on a real vector bundle `E → B` by fibrewise linear
isomorphisms `Φ g y : E (g⁻¹ • y) ≃L E y` (`TauCeti.LinearBundleAction`), moving a connection `∇`
to `g • ∇` (`TauCeti.LinearBundleAction.mapCovariantDerivative`). For a compact Lie group the Haar
average `∇^G` of `∇` is a smooth invariant connection
(`TauCeti.LinearBundleAction.averageCovariantDerivative`). This file shows that averaging keeps the
two compatibilities that make a connection Hermitian. That moving by a single `g` keeps them
(`TauCeti.LinearBundleAction.isMetricCompatible_mapCovariantDerivative`,
`TauCeti.LinearBundleAction.mapCovariantDerivative_apply_comm`) is in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LinearBundleAction`.

* **Metric compatibility.** If `E` carries a fibre metric preserved by the action and `∇` is
  metric, then the average `∇^G` is metric
  (`TauCeti.LinearBundleAction.isMetricCompatible_averageCovariantDerivative`).
* **Compatibility with an endomorphism field.** If `J` is a field of endomorphisms of the fibres
  commuting with the action, and `∇ (J σ) = J ∇ σ` on differentiable sections, then the same holds
  for `∇^G` at every point where `J` is differentiable
  (`TauCeti.LinearBundleAction.averageCovariantDerivative_apply_comm`). For a complex structure
  `J`, multiplication by `i` on a complex vector bundle, this says that the average of a
  complex-linear connection over a complex-linear action is complex linear.

Together with the existence of smooth metric connections
(`CovariantDerivative.exists_contMDiffCovariantDerivative_isMetricCompatible`) and the
complex-linear part of a connection (`CovariantDerivative.complexLinearPart`), this gives smooth
invariant Hermitian connections
(`exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm_and_smul_section`, in
`TauCeti.LinearBundleAction`): a smooth action of a compact Lie group on a smooth vector bundle,
preserving a smooth fibre metric and an orthogonal complex structure `J`, preserves a smooth
connection which is metric and for which `J` is parallel. For a complex vector bundle, a
complex-linear action preserving a Hermitian metric, and `J` multiplication by `i`, this is a smooth
invariant connection which is metric and complex linear
(`exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul_and_smul_section`, in
`TauCeti.LinearBundleAction`). Such connections are the input for an invariant connection Laplacian
`1 + ∇*∇` on a Hermitian bundle with a compact group action.

## The argument

For the average, `∇^G = ∇ + ∫ (g • ∇ - ∇) dμ(g)`. Relative to the metric connection `∇`, a
connection is metric exactly when its difference from `∇` is skew-adjoint
(`CovariantDerivative.isMetricCompatible_iff_inner_difference_add_inner_difference_eq_zero`); each
`g • ∇ - ∇` is, and the integral of skew-adjoint endomorphisms is skew-adjoint. In the same way
each `g • ∇ - ∇` commutes with `J`, since `g • ∇` and `∇` do, and so does their integral.

## Main results

* `TauCeti.LinearBundleAction.isMetricCompatible_averageCovariantDerivative`: averaging a metric
  connection over an isometric action gives a metric connection.
* `TauCeti.LinearBundleAction.averageCovariantDerivative_apply_comm`: averaging preserves
  commutation with an endomorphism field commuting with the action.
* `exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm_and_smul_section`
  (in `TauCeti.LinearBundleAction`): smooth invariant Hermitian connections exist.
* `exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul_and_smul_section`
  (in `TauCeti.LinearBundleAction`): the same for a complex-linear action on a complex vector bundle
  preserving a Hermitian metric.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §11 (invariant connections), and Vol. II, Chapter IX, §3 (almost complex
  connections).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §6 (`G`-invariant metrics and operators, obtained by averaging over a compact group).
-/

public section

open Bundle MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

namespace LinearBundleAction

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
  have hint := Φ.integrable_mapCovariantDerivative_difference_apply hΦ cov μ x (v := X)
  have := VectorBundle.finiteDimensional ℝ F E x
  -- `∇^G - ∇` is the integral of the differences `g • ∇ - ∇`; each of them is skew-adjoint, and so
  -- is their integral.
  rw [Φ.averageCovariantDerivative_difference_apply, Φ.averageCovariantDerivative_difference_apply,
    real_inner_comm w, ← integral_inner (hint u), ← integral_inner (hint w),
    ← integral_add ((hint u).const_inner w) ((hint w).const_inner u)]
  refine integral_eq_zero_of_ae (.of_forall fun g ↦ ?_)
  have h := (Φ.isMetricCompatible_mapCovariantDerivative hΦ' hiso hcov
    g).inner_difference_add_inner_difference_eq_zero hcov x X u w
  rw [real_inner_comm] at h
  exact h

/-- **The Haar average keeps compatibility with an endomorphism field commuting with the
action.** Let a compact Lie group act smoothly on `E`, and let `J` be a field of endomorphisms of
the fibres commuting with the action, `Φ g y ∘ J = J ∘ Φ g y`. If a smooth connection `∇` satisfies
`∇ (J σ) = J ∇ σ` on sections differentiable at the point, then so does its Haar average `∇^G` for
a finite measure `μ`, at every point `y` where `J` is differentiable. For a complex structure `J`
this says that the average of a complex-linear connection over a complex-linear action is complex
linear. -/
theorem averageCovariantDerivative_apply_comm [IsFiniteMeasure μ] {J : ∀ x, E x →L[ℝ] E x}
    {y : B} (hJ : MDiffAt (fun x ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ E z →L[ℝ] E z) x (J x)) y)
    (hΦJ : ∀ (g : G) (y : B) (u : E (g⁻¹ • y)), Φ g y (J (g⁻¹ • y) u) = J y (Φ g y u))
    (hcov : ∀ {σ : ∀ x, E x} {x : B}, MDiffAt (T% σ) x → ∀ v : TangentSpace IB x,
      cov (fun z ↦ J z (σ z)) x v = J x (cov σ x v))
    {σ : ∀ x, E x} (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.averageCovariantDerivative hΦ cov μ (fun z ↦ J z (σ z)) y v =
      J y (Φ.averageCovariantDerivative hΦ cov μ σ y v) := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ (by simp)
  have := VectorBundle.finiteDimensional ℝ F E y
  have hJσ : MDiffAt (T% fun z ↦ J z (σ z)) y := hJ.clm_bundle_apply hσ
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
  rw [(J y).integral_comp_comm (Φ.integrable_mapCovariantDerivative_difference_apply hΦ cov μ y
    (σ y) v)]

end Average

/-- **Smooth invariant Hermitian connections exist.** Let a compact Lie group `G` act smoothly on a
smooth real vector bundle `E` of finite rank over a σ-compact Hausdorff manifold modelled on a
finite-dimensional space, by fibrewise linear maps preserving a smooth fibre metric. Let `J` be a
smooth complex structure on `E`, `J² = -1`, which is orthogonal, `⟪J u, w⟫ = -⟪u, J w⟫`, and
commutes with the action. Then there is a smooth connection `∇` on `E` which is metric, for which
`J` is parallel, `∇ (J σ) = J ∇ σ` on sections differentiable at the point, and which is invariant
under the action: `∇ (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y` for `σ` differentiable at
`g⁻¹ • y`. It is the Haar average of the complex-linear part of any smooth metric connection. -/
theorem exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm_and_smul_section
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
  let μ : Measure G := haarProb G
  exact ⟨Φ.averageCovariantDerivative hΦ cov μ,
    Φ.contMDiffCovariantDerivative_averageCovariantDerivative hΦ cov μ,
    Φ.isMetricCompatible_averageCovariantDerivative hΦ cov μ hiso hmet,
    fun hσ v ↦ Φ.averageCovariantDerivative_apply_comm hΦ cov μ (hJd _) hΦJ hcomm hσ v,
    fun g _ _ hσ ↦ Φ.averageCovariantDerivative_smul_section hΦ cov μ g hσ⟩

/-- **Smooth invariant complex-linear metric connections exist.** Let a compact Lie group `G` act
smoothly on a smooth complex vector bundle `E` of finite rank over a σ-compact Hausdorff manifold
modelled on a finite-dimensional space, by fibrewise complex-linear maps preserving the norms of a
Hermitian metric whose real part is a smooth Riemannian metric. Then there is a smooth connection
`∇` on `E` which is metric for the real part of the Hermitian metric, complex linear,
`∇ (i σ) = i ∇ σ`, and invariant under the action,
`∇ (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`, on sections differentiable at the point. -/
theorem exists_contMDiffCovariantDerivative_isMetricCompatible_and_I_smul_and_smul_section
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
    [SigmaCompactSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]
    [ContMDiffVectorBundle ∞ F E IB]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle IB ∞ F E)
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [MulAction G B] (Φ : LinearBundleAction ℂ F E G)
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (hnorm : ∀ (g : G) (y : B) (u : E (g⁻¹ • y)), ‖Φ g y u‖ = ‖u‖) :
    ∃ cov : CovariantDerivative IB F E, CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x); cov.IsMetricCompatible) ∧
      (∀ {σ : ∀ x, E x} {x : B},
        MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (σ z)) x →
        ∀ v : TangentSpace IB x, cov (Complex.I • σ) x v = Complex.I • cov σ x v) ∧
      ∀ (g : G) {σ : ∀ x, E x} {y : B},
        MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun z ↦ TotalSpace.mk' F z (σ z)) (g⁻¹ • y) →
        cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
          ((Φ g y : E (g⁻¹ • y) →L[ℂ] E y).restrictScalars ℝ) ∘L cov σ (g⁻¹ • y) ∘L
            mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  -- The action preserves the real part of the Hermitian metric, for which `i` is skew-adjoint.
  have hiso (g : G) (y : B) (u w : E (g⁻¹ • y)) :
      inner ℝ (Φ.restrictScalars ℝ g y u) (Φ.restrictScalars ℝ g y w) = inner ℝ u w := by
    simpa using ((LinearMap.norm_map_iff_inner_map_map
      ((Φ g y : E (g⁻¹ • y) →L[ℂ] E y).restrictScalars ℝ)).1 (hnorm g y)) u w
  have hskew (y : B) (u w : E y) :
      inner ℝ ((Complex.smulIEquiv (E y) : E y →L[ℝ] E y) u) w =
        -inner ℝ u ((Complex.smulIEquiv (E y) : E y →L[ℝ] E y) w) := by
    simp [real_inner_eq_re_inner ℂ, inner_smul_left, inner_smul_right]
  obtain ⟨cov, hcov, hmet, hI, hinv⟩ :=
    exists_contMDiffCovariantDerivative_isMetricCompatible_and_apply_comm_and_smul_section
      (IB := IB) (IG := IG) (Φ.restrictScalars ℝ) (by simpa using hΦ) hiso
      (contMDiff_smulIEquiv_bundle (IB := IB) (G := F) (W := E) (n := ∞))
      (fun y ↦ by ext u; simp [smul_smul]) hskew (fun g y u ↦ by simp)
  exact ⟨cov, hcov, hmet, fun hσ v ↦ by simpa [Pi.smul_def] using hI hσ v,
    fun g _ _ hσ ↦ by simpa using hinv g hσ⟩

end LinearBundleAction

end TauCeti
