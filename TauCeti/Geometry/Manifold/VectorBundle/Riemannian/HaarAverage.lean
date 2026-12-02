/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Riemannian.HaarAverage
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

/-!
# Smooth invariant fibre metrics by Haar averaging

Let a compact group `G` which is a manifold, for instance a compact Lie group, act on a `C^n` real
vector bundle `E → B` of finite rank by linear isomorphisms of the fibres covering an action on
`B` (`TauCeti.LinearBundleAction`), and suppose the action is `C^n`: the map
`(g, v) ↦ g⁻¹ • v` of `G × E` to `E`, sending a vector `v` over `y` to `(Φ g y)⁻¹ v` over
`g⁻¹ • y`, is `C^n`. For a nonzero finite measure `μ` on `G`, the average of a `C^n` Riemannian
metric `h` on `E`,

`h_G y (u, v) = ∫ h (g⁻¹ • y) ((Φ g y)⁻¹ u, (Φ g y)⁻¹ v) dμ(g)`,

which is a continuous Riemannian metric (`TauCeti.LinearBundleAction.averageMetric`), is then a
`C^n` Riemannian metric (`TauCeti.LinearBundleAction.contMDiffAverageMetric`). When `μ` is
left-invariant, such as a Haar measure, every element of `G` acts isometrically for it
(`TauCeti.LinearBundleAction.inner_contMDiffAverageMetric_apply_apply`), so over a σ-compact
Hausdorff base every `C^n` linear action of a compact Lie group on a `C^n` vector bundle preserves
a `C^n` Riemannian metric
(`TauCeti.LinearBundleAction.exists_contMDiffRiemannianMetric_inner_apply_apply_eq`).

Invariant smooth fibre metrics are the first choice made before averaging operators over a compact
group or forming equivariant connections and Laplacians: for such a metric the action is isometric
on the fibres (`TauCeti.LinearBundleAction.toIsometricBundleAction`), which, together with an
invariant density on the base, makes the action on `L²` sections unitary.

## The argument

Smoothness is checked in the trivialization `e` of `E` at a point `x₀`. Read in the induced
trivialization of the bundle of bilinear forms, the averaged metric at `y` near `x₀` is the
bilinear form `(v, w) ↦ h_G y (e⁻¹ v, e⁻¹ w)` on the model fibre. Since the model fibre is
finite-dimensional, this family is `C^n` once each of its values on fixed `v`, `w` is
(`TauCeti.contMDiffAt_clm_apply`). That value is the integral over the compact manifold `G` of
`h (g⁻¹ • y) ((Φ g y)⁻¹ e⁻¹ v, (Φ g y)⁻¹ e⁻¹ w)`, which is jointly `C^n` in `(y, g)`: the vectors
`(Φ g y)⁻¹ e⁻¹ v` are the images of the `C^n` local section `y ↦ e⁻¹ v` under the `C^n` action,
and the metric `h` is a `C^n` section of the bundle of bilinear forms. Differentiation under the
integral over a compact manifold of parameters (`TauCeti.contMDiffAt_parametric_integral`) then
gives the claim. This is the argument of `TauCeti.measureAverageRiemannianMetric` for metrics on
the tangent bundle, with the differentials of the action replaced by the fibre maps `Φ g y`.

## Main definitions

* `TauCeti.LinearBundleAction.contMDiffAverageMetric`: the `μ`-average of a `C^n` Riemannian
  metric over a `C^n` linear bundle action, as a `C^n` Riemannian metric.

## Main results

* `TauCeti.LinearBundleAction.contMDiffAverageMetric_inner_apply`: the averaged metric is the
  integral of the metrics moved by the group.
* `TauCeti.LinearBundleAction.inner_contMDiffAverageMetric_apply_apply`: for a left-invariant
  measure the averaged metric is invariant.
* `TauCeti.LinearBundleAction.contMDiffAverageMetric_eq_self_iff`: averaging with a probability
  measure fixes exactly the invariant metrics.
* `TauCeti.LinearBundleAction.exists_contMDiffRiemannianMetric_inner_apply_apply_eq`: a `C^n`
  linear action of a compact Lie group on a `C^n` vector bundle of finite rank over a σ-compact
  Hausdorff manifold preserves a `C^n` Riemannian metric.
* `TauCeti.LinearBundleAction.contMDiffAverageMetric_inner_smul_I`: for an action by
  complex-linear maps on a complex bundle, averaging keeps invariance under multiplication by `i`,
  so the action preserves the real part of a `C^n` Hermitian metric
  (`exists_contMDiffRiemannianMetric_inner_apply_apply_eq_and_inner_smul_I`).

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (invariant metrics on
  `G`-vector bundles over compact groups, by averaging).
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press (1972),
  Chapter VI (smooth actions of compact Lie groups and their invariant Riemannian metrics).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Function
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace LinearBundleAction

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [MulAction G B] {n : ℕ∞}
  (Φ : LinearBundleAction ℝ F E G)

variable [ContMDiffVectorBundle n F E IB]

/-- The vectors `(Φ g y)⁻¹ (e⁻¹ v)` over `g⁻¹ • y`, for the trivialization `e` of `E` at `x₀` and a
fixed `v` in the model fibre, depend `C^n` on `(y, g)` near `x₀`. -/
private theorem contMDiffAt_symm_symmL
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (x₀ : B) (g₀ : G) (v : F) :
    ContMDiffAt (IB.prod IG) (IB.prod 𝓘(ℝ, F)) n
      (fun p : B × G ↦ TotalSpace.mk' F (p.2⁻¹ • p.1)
        ((Φ p.2 p.1).symm ((trivializationAt F E x₀).symmL ℝ p.1 v))) (x₀, g₀) := by
  set e := trivializationAt F E x₀
  -- The local section `y ↦ e⁻¹ v` is `C^n` at `x₀`, since it reads as the constant `v` in `e`.
  have hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ TotalSpace.mk' F y (e.symmL ℝ y v)) x₀ := by
    refine (e.contMDiffAt_section_iff (mem_baseSet_trivializationAt F E x₀)).2 ?_
    refine (contMDiffAt_const (c := v)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)] with y hy
    simp [e.symmL_apply hy, e.apply_mk_symm hy]
  exact (hΦ _).comp (x₀, g₀) (contMDiffAt_snd.prodMk (hs.comp (x₀, g₀) contMDiffAt_fst))

/-- The metric `h` on two vectors over `y`, moved back by `g`, and read through the trivialization
`e` of `E` at `x₀`, is `C^n` in `(y, g)` near `x₀`. -/
private theorem contMDiffAt_inner_symm_symmL (h : ContMDiffRiemannianMetric IB n F E)
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))
    (x₀ : B) (g₀ : G) (v w : F) :
    ContMDiffAt (IB.prod IG) 𝓘(ℝ) n
      (uncurry fun (y : B) (g : G) ↦ h.inner (g⁻¹ • y)
        ((Φ g y).symm ((trivializationAt F E x₀).symmL ℝ y v))
        ((Φ g y).symm ((trivializationAt F E x₀).symmL ℝ y w))) (x₀, g₀) := by
  have hv := contMDiffAt_symm_symmL Φ hΦ x₀ g₀ v
  have hw := contMDiffAt_symm_symmL Φ hΦ x₀ g₀ w
  have hcoeff := (h.contMDiff _).comp (x₀, g₀) (contMDiffAt_totalSpace_iff.mp hv).1
  exact (contMDiffAt_totalSpace_iff.mp
    (hcoeff.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial B ℝ) hv hw)).2

variable [IsManifold IB n B] [IsManifold IG n G] [FiniteDimensional ℝ F] [CompactSpace G]
  [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [NeZero μ] (h : ContMDiffRiemannianMetric IB n F E)

/-- The averaged metric is a `C^n` section of the bundle of bilinear forms. -/
private theorem contMDiff_averageMetric
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) y
        ((Φ.averageMetric μ h.toContinuousRiemannianMetric).inner y)) := by
  intro x₀
  set e := trivializationAt F E x₀
  -- In the trivialization at `x₀`, the averaged form is `(v, w) ↦ h_G y (e⁻¹ v, e⁻¹ w)`.
  have hcoord (y : B) (hy : y ∈ e.baseSet) :
      (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ E y →L[ℝ] E y →L[ℝ] ℝ) x₀
        ⟨y, (Φ.averageMetric μ h.toContinuousRiemannianMetric).inner y⟩).2 =
      ((Φ.averageMetric μ h.toContinuousRiemannianMetric).inner y).bilinearComp
        (e.symmL ℝ y) (e.symmL ℝ y) := by
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, hy, e]
  refine (contMDiffAt_section_iff x₀).2 (ContMDiffAt.congr_of_eventuallyEq ?_
    (eventually_of_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E x₀)) hcoord))
  -- Each of its values is an integral over the compact group of a `C^n` function.
  refine contMDiffAt_clm_apply.2 fun v ↦ contMDiffAt_clm_apply.2 fun w ↦ ?_
  simp only [ContinuousLinearMap.bilinearComp_apply, averageMetric_inner_apply]
  exact contMDiffAt_parametric_integral (J := IG)
    fun g₀ ↦ contMDiffAt_inner_symm_symmL Φ h hΦ x₀ g₀ v w

/-- **The Haar average of a `C^n` Riemannian metric.** For a `C^n` linear action `Φ` of a compact
group `G`, which is a manifold, on a `C^n` vector bundle of finite rank, a nonzero finite measure
`μ` on `G` and a `C^n` Riemannian metric `h`, the `C^n` Riemannian metric
`h_G y (u, v) = ∫ h (g⁻¹ • y) ((Φ g y)⁻¹ u, (Φ g y)⁻¹ v) dμ(g)`. It is the continuous metric
`TauCeti.LinearBundleAction.averageMetric` of `h`
(`TauCeti.LinearBundleAction.toContinuousRiemannianMetric_contMDiffAverageMetric`). When `μ` is
left-invariant, the action is isometric for it
(`TauCeti.LinearBundleAction.inner_contMDiffAverageMetric_apply_apply`). -/
def contMDiffAverageMetric
    (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) n
      fun q : G × TotalSpace F E ↦
        TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd)) :
    ContMDiffRiemannianMetric IB n F E where
  inner := (Φ.averageMetric μ h.toContinuousRiemannianMetric).inner
  symm := (Φ.averageMetric μ h.toContinuousRiemannianMetric).symm
  pos := (Φ.averageMetric μ h.toContinuousRiemannianMetric).pos
  isVonNBounded := (Φ.averageMetric μ h.toContinuousRiemannianMetric).isVonNBounded
  contMDiff := contMDiff_averageMetric Φ μ h hΦ

variable (hΦ : ContMDiff (IG.prod (IB.prod 𝓘(ℝ, F))) (IB.prod 𝓘(ℝ, F)) n
  fun q : G × TotalSpace F E ↦
    TotalSpace.mk' F (q.1⁻¹ • q.2.proj) ((Φ q.1 q.2.proj).symm q.2.snd))

/-- The `C^n` average of a `C^n` metric is, as a continuous metric, the average of `h` as a
continuous metric. In particular the action is an isometric bundle action on the copy of `E`
carrying it (`TauCeti.LinearBundleAction.toIsometricBundleAction`). -/
@[simp]
theorem toContinuousRiemannianMetric_contMDiffAverageMetric :
    (Φ.contMDiffAverageMetric μ h hΦ).toContinuousRiemannianMetric =
      Φ.averageMetric μ h.toContinuousRiemannianMetric :=
  (rfl)

/-- The averaged metric is the integral of the metric `h` on the vectors moved back by the group. -/
theorem contMDiffAverageMetric_inner_apply (y : B) (u v : E y) :
    (Φ.contMDiffAverageMetric μ h hΦ).inner y u v =
      ∫ g, h.inner (g⁻¹ • y) ((Φ g y).symm u) ((Φ g y).symm v) ∂μ :=
  averageMetric_inner_apply Φ μ h.toContinuousRiemannianMetric y u v

/-- **The averaged metric is invariant.** For a left-invariant measure `μ`, every element `k` of
the group acts isometrically for the averaged metric. -/
theorem inner_contMDiffAverageMetric_apply_apply [MeasurableMul G] [μ.IsMulLeftInvariant] (k : G)
    (y : B) (u v : E (k⁻¹ • y)) :
    (Φ.contMDiffAverageMetric μ h hΦ).inner y (Φ k y u) (Φ k y v) =
      (Φ.contMDiffAverageMetric μ h hΦ).inner (k⁻¹ • y) u v :=
  inner_averageMetric_apply_apply Φ μ h.toContinuousRiemannianMetric k y u v

/-- **Averaging fixes exactly the invariant metrics.** For a probability measure `μ`, averaging
gives back `h` if and only if the action is isometric for `h`. -/
theorem contMDiffAverageMetric_eq_self_iff [IsProbabilityMeasure μ] [MeasurableMul G]
    [μ.IsMulLeftInvariant] :
    Φ.contMDiffAverageMetric μ h hΦ = h ↔
      ∀ (k : G) (y : B) (u v : E (k⁻¹ • y)),
        h.inner y (Φ k y u) (Φ k y v) = h.inner (k⁻¹ • y) u v := by
  refine ⟨fun hh ↦ hh ▸ Φ.inner_contMDiffAverageMetric_apply_apply μ h hΦ, fun hh ↦ ?_⟩
  ext y u v
  exact congr($(averageMetric_inner_of_forall Φ μ h.toContinuousRiemannianMetric hh) y u v)

omit [IsManifold IB n B] [MeasurableSpace G] [OpensMeasurableSpace G] in
include hΦ in
/-- **Smooth invariant metrics exist.** A `C^n` linear action of a compact group which is a
manifold, such as a compact Lie group, on a `C^n` real vector bundle of finite rank over a
σ-compact Hausdorff manifold modelled on a finite-dimensional space preserves some `C^n` Riemannian
metric: the Haar average of any `C^n` Riemannian metric. -/
theorem exists_contMDiffRiemannianMetric_inner_apply_apply_eq [IsTopologicalGroup G]
    [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [IsManifold IB ∞ B] :
    ∃ h : ContMDiffRiemannianMetric IB n F E, ∀ (k : G) (y : B) (u v : E (k⁻¹ • y)),
      h.inner y (Φ k y u) (Φ k y v) = h.inner (k⁻¹ • y) u v := by
  have : IsManifold IB n B := .of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨h₀⟩ := nonempty_contMDiffRiemannianMetric (IB := IB) (n := n) (F := F) (E := E)
  borelize G
  exact ⟨Φ.contMDiffAverageMetric Measure.haar h₀ hΦ,
    Φ.inner_contMDiffAverageMetric_apply_apply Measure.haar h₀ hΦ⟩

section Hermitian

/-! ### Hermitian metrics

On a complex vector bundle, a real metric invariant under multiplication by `i` is the real part
of a Hermitian metric (`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`). Averaging over
an action by complex-linear maps keeps this invariance, so such an action preserves a `C^n`
Hermitian metric. -/

variable [∀ x, Module ℂ (E x)]

/-- **Averaging over complex-linear actions keeps `i`-invariance.** If the fibre maps of the action
commute with multiplication by `i` and `h` is invariant under multiplication by `i`, so is the
averaged metric. -/
theorem contMDiffAverageMetric_inner_smul_I
    (hI : ∀ (k : G) (y : B) (u : E (k⁻¹ • y)), Φ k y (Complex.I • u) = Complex.I • Φ k y u)
    (hh : ∀ (y : B) (u v : E y), h.inner y (Complex.I • u) (Complex.I • v) = h.inner y u v)
    (y : B) (u v : E y) :
    (Φ.contMDiffAverageMetric μ h hΦ).inner y (Complex.I • u) (Complex.I • v) =
      (Φ.contMDiffAverageMetric μ h hΦ).inner y u v := by
  simp only [contMDiffAverageMetric_inner_apply]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  -- The inverse fibre maps commute with multiplication by `i` as well.
  have hsymm (w : E y) : (Φ g y).symm (Complex.I • w) = Complex.I • (Φ g y).symm w :=
    (Φ g y).symm_apply_eq.2 (by rw [hI, ContinuousLinearEquiv.apply_symm_apply])
  simp only [hsymm, hh]

omit [IsManifold IB n B] [FiniteDimensional ℝ F] [MeasurableSpace G] [OpensMeasurableSpace G] in
include hΦ in
/-- **Smooth invariant Hermitian metrics exist.** A `C^n` action of a compact group which is a
manifold, such as a compact Lie group, by complex-linear maps on a `C^n` complex vector bundle of
finite rank over a σ-compact Hausdorff manifold modelled on a finite-dimensional space preserves
some `C^n` real metric invariant under multiplication by `i`, that is, the real part of a `C^n`
Hermitian metric. -/
theorem exists_contMDiffRiemannianMetric_inner_apply_apply_eq_and_inner_smul_I
    [IsTopologicalGroup G] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, ContinuousConstSMul ℂ (E x)] [VectorBundle ℂ F E]
    [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] [IsManifold IB ∞ B]
    (hI : ∀ (k : G) (y : B) (u : E (k⁻¹ • y)), Φ k y (Complex.I • u) = Complex.I • Φ k y u) :
    ∃ h : ContMDiffRiemannianMetric IB n F E,
      (∀ (k : G) (y : B) (u v : E (k⁻¹ • y)),
        h.inner y (Φ k y u) (Φ k y v) = h.inner (k⁻¹ • y) u v) ∧
      ∀ (y : B) (u v : E y), h.inner y (Complex.I • u) (Complex.I • v) = h.inner y u v := by
  have : IsManifold IB n B := .of_le (WithTop.coe_le_coe.2 le_top)
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  obtain ⟨h₀, hh₀⟩ := exists_contMDiffRiemannianMetric_inner_smul_I (IB := IB) (n := n) (F := F)
    (V := E)
  borelize G
  exact ⟨Φ.contMDiffAverageMetric Measure.haar h₀ hΦ,
    Φ.inner_contMDiffAverageMetric_apply_apply Measure.haar h₀ hΦ,
    Φ.contMDiffAverageMetric_inner_smul_I Measure.haar h₀ hΦ hI hh₀⟩

end Hermitian

end LinearBundleAction

end TauCeti
