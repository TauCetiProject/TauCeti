/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LinearBundleAction
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Existence
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Invariant connections by Haar averaging

Let a group `G`, which is a manifold, act on a manifold `B` and on a smooth real vector bundle
`E → B` of finite rank by fibrewise linear isomorphisms `Φ g y : E (g⁻¹ • y) ≃L E y` covering the
action on `B` (`TauCeti.LinearBundleAction`), smoothly in the sense that `(g, v) ↦ g⁻¹ • v` is
smooth on `G × E`. Each `g` moves a connection `∇` on `E` to the connection `g • ∇`
(`TauCeti.LinearBundleAction.mapCovariantDerivative`). For a probability measure `μ` on `G`, the
**Haar average** of `∇` is the connection

`∇^G = ∇ + ∫ (g • ∇ - ∇) dμ(g)`

(`TauCeti.LinearBundleAction.averageCovariantDerivative`), where `g • ∇ - ∇` is the
`Hom(E, E)`-valued one-form `CovariantDerivative.difference`. On sections differentiable at `y` it
is the average of the moved connections, `∇^G σ y = ∫ (g • ∇) σ y dμ(g)`
(`TauCeti.LinearBundleAction.averageCovariantDerivative_apply`).

* **Invariance.** When `μ` is left-invariant, `∇^G` commutes with the action:
  `∇^G (g • σ) y = Φ g y ∘ ∇^G σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`
  (`TauCeti.LinearBundleAction.averageCovariantDerivative_smul_section`), since
  `g • (h • ∇) = (g * h) • ∇` and the measure is invariant under `h ↦ g * h`.
* **Smoothness.** When `G` is a compact Lie group and `∇` is smooth, `∇^G` is smooth
  (`TauCeti.LinearBundleAction.contMDiffCovariantDerivative_averageCovariantDerivative`).
* **Existence.** Hence a smooth action of a compact Lie group on a smooth vector bundle of finite
  rank, over a σ-compact Hausdorff base, preserves some smooth connection
  (`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`): the Haar average
  of any smooth connection, which exists by a partition of unity
  (`CovariantDerivative.exists_contMDiffCovariantDerivative`).

The difference `g • ∇ - ∇` is a tensor, so the average is a connection with no integrability
condition on sections. Its smoothness is the main point. In the trivializations of `E` and `TB` at
`x₀`, the averaged one-form evaluated on the sections `σ` and `X` with constant coordinates is the
integral over `G` of the coordinates of `(g • ∇) σ y (X y) - ∇ σ y (X y)`. The first term is
`Φ g y` applied to the covariant derivative, along the smooth map `(y, g) ↦ g⁻¹ • y`, of the
section `(y, g) ↦ (Φ g y)⁻¹ (σ y)` in the direction `(X y, 0)`, which is jointly smooth in `(y, g)`
(`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`). Smoothness of integrals over a
compact manifold of parameters (`TauCeti.contMDiffAt_parametric_integral`) concludes. This is the
argument of `TauCeti.LinearBundleAction.contMDiffAverageMetric` for fibre metrics, with the
connection moved by the action in place of the metric.

## Main definitions

* `TauCeti.LinearBundleAction.averageCovariantDerivative`: the Haar average `∇^G` of a connection.

## Main results

* `TauCeti.LinearBundleAction.averageCovariantDerivative_apply`: `∇^G` is the average of the moved
  connections on differentiable sections.
* `TauCeti.LinearBundleAction.averageCovariantDerivative_smul_section`: `∇^G` is invariant.
* `TauCeti.LinearBundleAction.contMDiffCovariantDerivative_averageCovariantDerivative`: `∇^G` is
  smooth.
* `TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`: smooth invariant
  connections exist.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §6 (invariant connections).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §6 (`G`-invariant metrics and operators, obtained by averaging over a compact group).
-/

@[expose] public section

open Bundle MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace TauCeti

namespace LinearBundleAction

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E IB]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
  (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
    fun q : G × TotalSpace F E ↦
      TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))

omit [FiniteDimensional ℝ EB] [T2Space B] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F E IB] in
/-- A one-form with values in `Hom(E, E)` read in the trivializations at `x₀`. -/
private theorem trivializationAt_hom_apply_apply (x₀ : B) {y : B}
    (hy : y ∈ (trivializationAt F E x₀).baseSet)
    (hyT : y ∈ (trivializationAt EB (TangentSpace IB) x₀).baseSet)
    (L : E y →L[ℝ] TangentSpace IB y →L[ℝ] E y) (w : F) (v : EB) :
    (trivializationAt (F →L[ℝ] EB →L[ℝ] F) (fun x ↦ E x →L[ℝ] TangentSpace IB x →L[ℝ] E x) x₀
      ⟨y, L⟩).2 w v =
      (trivializationAt F E x₀ ⟨y, L ((trivializationAt F E x₀).symm y w)
        ((trivializationAt EB (TangentSpace IB) x₀).symm y v)⟩).2 := by
  have hy' : y ∈ (trivializationAt (EB →L[ℝ] F) (fun x ↦ TangentSpace IB x →L[ℝ] E x) x₀).baseSet :=
    ⟨hyT, hy⟩
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy,
    Trivialization.coe_linearMapAt_of_mem _ hy', Trivialization.symmL_apply _ hyT]

include hΦ

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB] in
/-- Each element acts differentiably on the total space. -/
theorem mdifferentiable_symm_of_contMDiff (g : G) :
    MDifferentiable (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F))
      fun v : TotalSpace F E ↦ TotalSpace.mk' F (g⁻¹ • v.proj) ((Φ g v.proj).symm v.snd) :=
  (hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F E IB] in
/-- The map `(y, g) ↦ g⁻¹ • y` on the base is smooth. -/
private theorem contMDiff_inv_smul_of_contMDiff :
    ContMDiff (IB.prod IG) IB ∞ fun p : B × G ↦ p.2⁻¹ • p.1 :=
  (contMDiff_proj (E := E)).comp
    (hΦ.comp (contMDiff_snd.prodMk ((contMDiff_zeroSection ℝ E).comp contMDiff_fst)))

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] in
/-- **The moved connection as a covariant derivative along the action.** For a section `σ`
differentiable at `y`, `(g • ∇) σ y v` is `Φ g y` applied to the covariant derivative, along the
map `(y, g) ↦ g⁻¹ • y`, of the section `(y, g) ↦ (Φ g y)⁻¹ (σ y)` in the direction `(v, 0)`. -/
private theorem mapCovariantDerivative_apply_eq_alongMap (cov : CovariantDerivative IB F E) (g : G)
    {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov σ y v =
      Φ g y (cov.alongMap (IB.prod IG) (fun p : B × G ↦ p.2⁻¹ • p.1)
        (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) (y, g) (v, 0)) := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ
  have hact := (Φ.contMDiff_inv_smul_of_contMDiff hΦ).mdifferentiable (by simp)
  have hι : MDifferentiableAt IB (IB.prod IG) (fun z : B ↦ (z, g)) y :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hW : MDifferentiableAt (IB.prod IG) (IB.prod 𝓘(ℝ, F))
      (fun p : B × G ↦ TotalSpace.mk' F (p.2⁻¹ • p.1) ((Φ p.2 p.1).symm (σ p.1))) (y, g) :=
    ((hΦ.mdifferentiable (by simp)) _).comp (y, g)
      (mdifferentiableAt_snd.prodMk (hσ.comp (y, g) mdifferentiableAt_fst))
  have hcomp := congrArg (· v) (cov.alongMap_comp (fun p : B × G ↦ p.2⁻¹ • p.1)
    (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) hι (hact _)
    (Manifold.mdifferentiableAt_sectionCoord _ _ hW (mem_baseSet_trivializationAt F E _)))
  rw [mfderiv_prod_left] at hcomp
  have hpull := congrArg (· v) (cov.alongMap_pullback (fun z : B ↦ g⁻¹ • z)
    (Φ.mdifferentiable_inv_smul (hΦ' g) y) (Φ.mdifferentiableAt_inv_smul_section hΦ' g hσ))
  have hfun : (fun z : B ↦ (Φ g z).symm (σ z)) =
      fun z ↦ Φ g⁻¹ (g⁻¹ • z) (σ (g⁻¹⁻¹ • g⁻¹ • z)) :=
    funext fun z ↦ (Φ.map_inv_eq_symm g σ z).symm
  rw [mapCovariantDerivative_apply]
  congr 1
  refine (hpull.symm.trans ?_).trans hcomp
  exact congrArg (fun W ↦ cov.alongMap IB (fun z : B ↦ g⁻¹ • z) W y v) hfun.symm

variable [LieGroup IG ∞ G]

/-- **Joint smoothness of the moved connections.** For a smooth connection, a section `σ` and a
vector field `X` smooth at `x₀`, the vectors `(g • ∇) σ y (X y)`, written as the covariant
derivatives along the action of `mapCovariantDerivative_apply_eq_alongMap`, depend smoothly on
`(y, g)` near `(x₀, g₀)`. -/
private theorem contMDiffAt_apply_alongMap
    (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {σ : ∀ x, E x} {X : Π x : B, TangentSpace IB x} {x₀ : B} (g₀ : G)
    (hσ : CMDiffAt ∞ (T% σ) x₀) (hX : CMDiffAt ∞ (T% X) x₀) :
    ContMDiffAt (IB.prod IG) (IB.prod 𝓘(ℝ, F)) ∞
      (fun p : B × G ↦ TotalSpace.mk' F p.1 (Φ p.2 p.1 (cov.alongMap (IB.prod IG)
        (fun p : B × G ↦ p.2⁻¹ • p.1) (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) p (X p.1, 0))))
      (x₀, g₀) := by
  have hW : ContMDiffAt (IB.prod IG) (IB.prod 𝓘(ℝ, F)) ∞
      (fun p : B × G ↦ TotalSpace.mk' F (p.2⁻¹ • p.1) ((Φ p.2 p.1).symm (σ p.1))) (x₀, g₀) :=
    hΦ.contMDiffAt.comp (x₀, g₀) (contMDiffAt_snd.prodMk (hσ.comp (x₀, g₀) contMDiffAt_fst))
  -- The vector field `(X, 0)` on `B × G`.
  have hXp : ContMDiffAt (IB.prod IG) ((IB.prod IG).prod 𝓘(ℝ, EB × EG)) ∞
      (fun p : B × G ↦ TotalSpace.mk' (EB × EG) (E := TangentSpace (IB.prod IG)) p
        ((X p.1, 0) : TangentSpace (IB.prod IG) p)) (x₀, g₀) :=
    (contMDiff_equivTangentBundleProd_symm (I := IB) (M := B) (I' := IG) (M' := G)).contMDiffAt.comp
      (x₀, g₀) ((hX.comp (x₀, g₀) contMDiffAt_fst).prodMk
        ((contMDiff_zeroSection ℝ (TangentSpace IG : G → Type _)).contMDiffAt.comp (x₀, g₀)
          contMDiffAt_snd))
  have htop : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
  have : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) F E IB := by rw [htop]; infer_instance
  have hA := cov.contMDiffAt_alongMap_apply_of_contMDiffAt (n := ∞)
    (by rw [htop]; exact (Φ.contMDiff_inv_smul_of_contMDiff hΦ).contMDiffAt)
    (by rw [htop]; exact hW) hXp
  -- Move the result forward by `g`, which is moving it back by `g⁻¹`.
  refine (hΦ.contMDiffAt.comp (x₀, g₀)
    (((contMDiff_inv IG ∞).contMDiffAt.comp (x₀, g₀) contMDiffAt_snd).prodMk
      hA)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  exact Φ.totalSpaceMk_apply p.2 p.1 _

variable (cov : CovariantDerivative IB F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- The difference `g • ∇ - ∇` depends continuously on `g`. -/
private theorem continuous_difference_apply (y : B) (u : E y) (v : TangentSpace IB y) :
    Continuous fun g : G ↦
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
        cov y u v := by
  set σ := FiberBundle.extend F u
  set X := FiberBundle.extend EB (E := TangentSpace IB) v
  have hσ : CMDiffAt ∞ (T% σ) y := FiberBundle.contMDiffAt_extend IB F u
  have hX : CMDiffAt ∞ (T% X) y := FiberBundle.contMDiffAt_extend IB EB (V := TangentSpace IB) v
  have hval (g : G) :
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
        cov y u v =
      Φ g y (cov.alongMap (IB.prod IG) (fun p : B × G ↦ p.2⁻¹ • p.1)
        (fun p ↦ (Φ p.2 p.1).symm (σ p.1)) (y, g) (X y, 0)) - cov σ y (X y) := by
    have h := CovariantDerivative.difference_apply
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov) cov
      (hσ.mdifferentiableAt (by simp))
    simp only [σ, FiberBundle.extend_apply_self] at h
    rw [h, ← Φ.mapCovariantDerivative_apply_eq_alongMap hΦ cov g (hσ.mdifferentiableAt (by simp))]
    simp [X, σ]
  simp_rw [hval]
  refine Continuous.sub ?_ continuous_const
  refine ((FiberBundle.totalSpaceMk_isInducing F E y).continuous_iff).2 ?_
  refine continuous_iff_continuousAt.2 fun g₀ ↦ ?_
  exact ((Φ.contMDiffAt_apply_alongMap hΦ cov g₀ hσ hX).continuousAt).comp
    (continuous_const.prodMk continuous_id).continuousAt

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)

/-- **The Haar average of a connection.** For a smooth action `Φ` of a group `G`, a measure `μ` on
`G` and a connection `∇` on `E`, the connection `∇ + ∫ (g • ∇ - ∇) dμ(g)`. When `μ` is a
probability measure, on sections differentiable at `y` it is the average `∫ (g • ∇) dμ(g)` of the
moved connections (`TauCeti.LinearBundleAction.averageCovariantDerivative_apply`). -/
def averageCovariantDerivative : CovariantDerivative IB F E :=
  cov.addOneForm fun y ↦
    haveI := VectorBundle.finiteDimensional ℝ F E y
    -- The tangent space has no norm of its own: the differences are integrated with the tangent
    -- space read as its model space `EB`.
    show E y →L[ℝ] EB →L[ℝ] E y from ∫ g, (show E y →L[ℝ] EB →L[ℝ] E y from
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
        cov y) ∂μ

/-- The added one-form of the Haar average, evaluated on vectors. -/
private theorem averageCovariantDerivative_apply_eq_add [IsFiniteMeasure μ] (σ : ∀ x, E x) (y : B)
    (v : TangentSpace IB y) :
    Φ.averageCovariantDerivative hΦ cov μ σ y v = cov σ y v +
      ∫ g, (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
        cov y (σ y) v ∂μ := by
  have := VectorBundle.finiteDimensional ℝ F E y
  -- The differences, with the tangent space read as the model space, are continuous in `g`.
  have hc : Continuous fun g : G ↦ show E y →L[ℝ] EB →L[ℝ] E y from
      (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
        cov y :=
    continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦
      Φ.continuous_difference_apply hΦ cov y u v
  -- Unfold the Haar average to the integral of the differences, read in the model space.
  change cov σ y v + (∫ g, show E y →L[ℝ] EB →L[ℝ] E y from
    (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
      cov y ∂μ) (σ y) v = _
  rw [ContinuousLinearMap.integral_apply
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (σ y),
    ContinuousLinearMap.integral_apply
      ((hc.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)) v]
  rfl

omit [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B] [LieGroup IG ∞ G]
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] [CompactSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G] in
/-- The moved connections, on a section differentiable at `y`, are `∇` plus the differences. -/
private theorem mapCovariantDerivative_apply_eq_add (g : G) {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov σ y v =
      cov σ y v +
        (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
          cov y (σ y) v := by
  rw [CovariantDerivative.difference_apply _ _ hσ]
  simp

/-- **The Haar average is the average of the moved connections.** On a section `σ` differentiable
at `y`, `∇^G σ y = ∫ (g • ∇) σ y dμ(g)`. -/
theorem averageCovariantDerivative_apply [IsProbabilityMeasure μ] {σ : ∀ x, E x} {y : B}
    (hσ : MDiffAt (T% σ) y) (v : TangentSpace IB y) :
    Φ.averageCovariantDerivative hΦ cov μ σ y v =
      ∫ g, Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov σ y v ∂μ := by
  have := VectorBundle.finiteDimensional ℝ F E y
  simp_rw [Φ.averageCovariantDerivative_apply_eq_add,
    Φ.mapCovariantDerivative_apply_eq_add hΦ cov _ hσ]
  rw [integral_add (integrable_const _) ((Φ.continuous_difference_apply hΦ cov y (σ y) v)
    |>.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const, probReal_univ,
    one_smul]

/-- **The Haar average is invariant.** For a left-invariant probability measure `μ`, the Haar
average `∇^G` of a connection commutes with the action: on a section `σ` differentiable at
`g⁻¹ • y`, `∇^G (g • σ) y = Φ g y ∘ ∇^G σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`. -/
theorem averageCovariantDerivative_smul_section [IsProbabilityMeasure μ] [MeasurableMul G]
    [μ.IsMulLeftInvariant] (g : G)
    {σ : ∀ x, E x} {y : B} (hσ : MDiffAt (T% σ) (g⁻¹ • y)) :
    Φ.averageCovariantDerivative hΦ cov μ (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
      (Φ g y : E (g⁻¹ • y) →L[ℝ] E y) ∘L Φ.averageCovariantDerivative hΦ cov μ σ (g⁻¹ • y) ∘L
        mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Φ.averageCovariantDerivative_apply hΦ cov μ (Φ.mdifferentiableAt_smul_section hΦ' g hσ),
    Φ.averageCovariantDerivative_apply hΦ cov μ hσ, ContinuousLinearEquiv.coe_coe,
    ← ContinuousLinearEquiv.integral_comp_comm]
  -- `g • (h • ∇) = (g * h) • ∇`, and the measure is left-invariant.
  have h (k : G) : Φ g y (Φ.mapCovariantDerivative hΦ' k cov σ (g⁻¹ • y)
      (mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y v)) =
      Φ.mapCovariantDerivative hΦ' (g * k) cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y v := by
    rw [← Φ.mapCovariantDerivative_mapCovariantDerivative hΦ',
      Φ.mapCovariantDerivative_apply_smul]
    rfl
  simp_rw [h]
  exact (integral_mul_left_eq_self
    (fun k ↦ Φ.mapCovariantDerivative hΦ' k cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y v) g).symm

omit [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **Joint smoothness of the differences.** Let `σ` and `X` be the sections with constant
coordinates `w` and `v` in the trivializations of `E` and `TB` at `x₀`. The coordinates of
`(g • ∇ - ∇) (σ y) (X y)` in the trivialization at `x₀` are smooth in `(y, g)` near `(x₀, g₀)`. -/
private theorem contMDiffAt_trivializationAt_difference (x₀ : B) (g₀ : G) (w : F) (v : EB) :
    ContMDiffAt (IB.prod IG) 𝓘(ℝ, F) ∞ (Function.uncurry fun (y : B) (g : G) ↦
      (trivializationAt F E x₀ ⟨y,
        (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference cov y
          ((trivializationAt F E x₀).symm y w)
          ((trivializationAt EB (TangentSpace IB) x₀).symm y v)⟩).2) (x₀, g₀) := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ
  set e := trivializationAt F E x₀
  set eT := trivializationAt EB (TangentSpace IB) x₀
  have hU : e.baseSet ∩ eT.baseSet ∈ 𝓝 x₀ :=
    Filter.inter_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀))
      (eT.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EB (TangentSpace IB) x₀))
  set σ : ∀ x, E x := fun z ↦ e.symm z w
  set X : Π x : B, TangentSpace IB x := fun z ↦ eT.symm z v
  have hσ := e.contMDiffOn_section_symm (IB := IB) (n := ∞) e.open_baseSet subset_rfl
    (contMDiffOn_const (c := w))
  have hX := eT.contMDiffOn_section_symm (IB := IB) (n := ∞) eT.open_baseSet subset_rfl
    (contMDiffOn_const (c := v))
  -- The moved connection, as a covariant derivative along the action, is jointly smooth.
  have hA := (contMDiffAt_totalSpace_iff.1 (Φ.contMDiffAt_apply_alongMap hΦ cov g₀ (σ := σ)
    (hσ.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)))
    (hX.contMDiffAt (eT.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EB (TangentSpace IB) x₀))))).2
  -- So is the connection itself, which does not depend on `g`.
  have hcov : ContMDiffAt IB 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, cov σ y (X y)⟩).2) x₀ := by
    have htop : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    have h := cov.contMDiffOn_apply (e.open_baseSet.inter eT.open_baseSet) (X := X) (σ := σ)
      (hX.mono Set.inter_subset_right) (by rw [htop]; exact hσ.mono Set.inter_subset_left)
    exact (contMDiffAt_section_iff x₀).1 (h.contMDiffAt hU)
  refine (hA.sub (hcov.comp (x₀, g₀) contMDiffAt_fst)).congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds hU Filter.univ_mem] with p ⟨⟨hy, _⟩, _⟩
  have hσp : MDiffAt (T% σ) p.1 :=
    (hσ.contMDiffAt (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 := Φ.mapCovariantDerivative_apply_eq_alongMap hΦ cov p.2 hσp (X p.1)
  have h2 : (Φ.mapCovariantDerivative hΦ' p.2 cov).difference cov p.1 (σ p.1) (X p.1) =
      Φ.mapCovariantDerivative hΦ' p.2 cov σ p.1 (X p.1) - cov σ p.1 (X p.1) := by
    rw [CovariantDerivative.difference_apply _ _ hσp]
    rfl
  -- Restate the goal with `σ` and `X`, so that `h1` and `h2` can rewrite it.
  change (e ⟨p.1, _⟩).2 = (e ⟨p.1, _⟩).2 - (e ⟨p.1, _⟩).2
  rw [h2, ← h1]
  simp only [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, map_sub]

/-- In the trivializations at `x₀`, the averaged one-form evaluated on the sections with constant
coordinates `w` and `v` is the integral of the coordinates of the differences. -/
private theorem trivializationAt_averageOneForm_apply [IsFiniteMeasure μ] (x₀ : B) {y : B}
    (hy : y ∈ (trivializationAt F E x₀).baseSet)
    (hyT : y ∈ (trivializationAt EB (TangentSpace IB) x₀).baseSet) (w : F) (v : EB) :
    (trivializationAt (F →L[ℝ] EB →L[ℝ] F) (fun x ↦ E x →L[ℝ] TangentSpace IB x →L[ℝ] E x) x₀
      ⟨y, haveI := VectorBundle.finiteDimensional ℝ F E y
        show E y →L[ℝ] EB →L[ℝ] E y from ∫ g, (show E y →L[ℝ] EB →L[ℝ] E y from
          (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference
            cov y) ∂μ⟩).2 w v =
      ∫ g, (trivializationAt F E x₀ ⟨y,
        (Φ.mapCovariantDerivative (Φ.mdifferentiable_symm_of_contMDiff hΦ) g cov).difference cov y
          ((trivializationAt F E x₀).symm y w)
          ((trivializationAt EB (TangentSpace IB) x₀).symm y v)⟩).2 ∂μ := by
  have hΦ' := Φ.mdifferentiable_symm_of_contMDiff hΦ
  set e := trivializationAt F E x₀
  set eT := trivializationAt EB (TangentSpace IB) x₀
  have := VectorBundle.finiteDimensional ℝ F E y
  -- The tangent space has no norm of its own: the differences are integrated with the tangent
  -- space read as its model space `EB`, which is why the casts `show … from` appear.
  have hc : Continuous fun g : G ↦ show E y →L[ℝ] EB →L[ℝ] E y from
      (Φ.mapCovariantDerivative hΦ' g cov).difference cov y :=
    continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦
      Φ.continuous_difference_apply hΦ cov y u v
  have hint : (show E y →L[ℝ] EB →L[ℝ] E y from ∫ g,
      (show E y →L[ℝ] EB →L[ℝ] E y from
        (Φ.mapCovariantDerivative hΦ' g cov).difference cov y) ∂μ) (e.symm y w) (eT.symm y v) =
      ∫ g, (Φ.mapCovariantDerivative hΦ' g cov).difference cov y (e.symm y w) (eT.symm y v) ∂μ := by
    -- Unfold the outer cast, to apply the integral of linear maps to vectors.
    change (∫ g, show E y →L[ℝ] EB →L[ℝ] E y from
      (Φ.mapCovariantDerivative hΦ' g cov).difference cov y ∂μ) (e.symm y w) (eT.symm y v) = _
    rw [ContinuousLinearMap.integral_apply
        (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (e.symm y w),
      ContinuousLinearMap.integral_apply
        ((hc.clm_apply continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
        (eT.symm y v)]
    rfl
  refine (trivializationAt_hom_apply_apply x₀ hy hyT _ w v).trans ?_
  -- Restate the goal with the averaged form in the cast form of `hint`.
  change (e ⟨y, (show E y →L[ℝ] EB →L[ℝ] E y from ∫ g,
      (show E y →L[ℝ] EB →L[ℝ] E y from
        (Φ.mapCovariantDerivative hΦ' g cov).difference cov y) ∂μ) (e.symm y w) (eT.symm y v)⟩).2 =
    _
  rw [hint, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
    ← e.coe_continuousLinearEquivAt_eq (R := ℝ) hy, ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [e.coe_continuousLinearEquivAt_eq (R := ℝ) hy,
    e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]

/-- **The Haar average of a smooth connection is smooth.** -/
theorem contMDiffCovariantDerivative_averageCovariantDerivative [T2Space G] [IsFiniteMeasure μ] :
    CovariantDerivative.ContMDiffCovariantDerivative
      (Φ.averageCovariantDerivative hΦ cov μ) ∞ := by
  unfold averageCovariantDerivative
  refine CovariantDerivative.ContMDiffCovariantDerivative.addOneForm inferInstance fun x₀ ↦ ?_
  refine (contMDiffAt_section_iff x₀).2 (contMDiffAt_clm_apply.2 fun w ↦
    contMDiffAt_clm_apply.2 fun v ↦ ?_)
  -- In the trivializations at `x₀`, each value is an integral over the compact group of a function
  -- which is smooth in `(y, g)`.
  refine (contMDiffAt_parametric_integral (J := IG) (μ := μ) fun g₀ ↦
    Φ.contMDiffAt_trivializationAt_difference hΦ cov x₀ g₀ w v).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F E x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E x₀),
    (trivializationAt EB (TangentSpace IB) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EB (TangentSpace IB) x₀)] with y hy hyT
  exact Φ.trivializationAt_averageOneForm_apply hΦ cov μ x₀ hy hyT w v

end LinearBundleAction

/-- **Smooth invariant connections exist.** A smooth linear action of a compact Lie group `G` on a
smooth real vector bundle of finite rank, over a σ-compact Hausdorff manifold modelled on a
finite-dimensional space, preserves some smooth connection `∇`: for every `g` and every section `σ`
differentiable at `g⁻¹ • y`, `∇ (g • σ) y = Φ g y ∘ ∇ σ (g⁻¹ • y) ∘ d(g⁻¹ •)_y`. It is the Haar
average of any smooth connection. -/
theorem LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
    [SigmaCompactSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E IB]
    {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [CompactSpace G] [T2Space G] [MulAction G B] (Φ : LinearBundleAction ℝ F E G)
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) ∞
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    ∃ cov : CovariantDerivative IB F E, CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      ∀ (g : G) {σ : ∀ x, E x} {y : B}, MDiffAt (T% σ) (g⁻¹ • y) →
        cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
          (Φ g y : E (g⁻¹ • y) →L[ℝ] E y) ∘L cov σ (g⁻¹ • y) ∘L
            mfderiv IB IB (fun z : B ↦ g⁻¹ • z) y := by
  obtain ⟨cov, hcov⟩ := CovariantDerivative.exists_contMDiffCovariantDerivative
    (I := IB) (F := F) (V := E) (n := ⊤) (k := ∞) (by simp)
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup IG ∞
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hμ := Measure.haarMeasure_self (G := G) (K₀ := ⊤)
  rw [TopologicalSpace.PositiveCompacts.coe_top] at hμ
  have : IsProbabilityMeasure μ := ⟨hμ⟩
  exact ⟨Φ.averageCovariantDerivative hΦ cov μ,
    Φ.contMDiffCovariantDerivative_averageCovariantDerivative hΦ cov μ,
    fun g _ _ hσ ↦ Φ.averageCovariantDerivative_smul_section hΦ cov μ g hσ⟩

end TauCeti
