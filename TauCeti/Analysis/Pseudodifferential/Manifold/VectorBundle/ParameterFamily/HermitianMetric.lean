/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Conj
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Unitary
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.SectionTopology
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Multiplication
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SmoothFamily.SpecialCurve
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricChange.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.MeasureTheory.Function.LpSection.WithDensity

/-!
# Powers of continuous families of elliptic operators for varying metrics

Let `M` be a compact manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre. A Hermitian metric on `E` is given by its real part, a smooth
Riemannian metric on the fibres invariant under multiplication by `i`
(`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`).

Let `y ↦ P y` be a family of elliptic classical pseudodifferential operators of order `m > 0` on
the smooth sections of `E`, continuous in `y` on the Sobolev scale. Let `h_y` be Hermitian metrics
on `E` and `ν_y` measures on `M` with smooth positive densities. The Hilbert space `L²(E, h_y, ν_y)`
in which `P y` is realized varies with `y`. Suppose that all the realizations are self-adjoint with
compact resolvent and strictly positive. Then their spectral powers of exponents `-s` and `s` extend
to isomorphisms between the fixed Sobolev spaces `H^r(M; E)` and `H^{r + s m}(M; E)`. These depend
continuously on `y` in the operator norm in each of the following cases.

* `ν_y` is the Riemannian volume of a metric `g_y` on `M`, and `g_y` and `h_y` are continuous in
  `y`, in any topological space, for the `C^∞` topology
  (`Bundle.ContMDiffRiemannianMetric.frameTopology`). No smoothness in the parameter is assumed.
* `h_y = h_{c y}` and `ν_y = w_{c y} μ` for a continuous map `c` to a real normed space and families
  `h_p` of metrics and `w_p` of positive functions that are jointly smooth in `p` and the point.

The metrics need not be constant along the family, nor be presented as pullbacks of a fixed one:
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Metric` treats the
pullbacks `h(Φ_y ·, Φ_y ·)` of a fixed metric by given bundle automorphisms `Φ_y`, on copies of the
bundle. Here the bundle is not copied, and the automorphisms are constructed from the metrics.

## The argument

Let `T_y` be the canonical fibrewise isometry from `h_y` to a fixed metric `k`, which is
complex-linear (`Bundle.ContMDiffRiemannianMetric.complexMetricChangeBetween`), and let
`ν_y = w_y μ`. Multiplication by `√w_y T_y` is an invertible operator `G_y` of order `0` on the
smooth sections, and it extends to a unitary from `L²(E, h_y, ν_y)` to `L²(E, k, μ)`. It carries the
realization of `P` to that of `G_y P G_y⁻¹`, hence one spectral power to the other. The conjugated
powers are continuous by `continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj`
in the namespace `TauCeti.IsSectionClassicalElliptic`, provided that `G_y` is continuous in `y` on
the Sobolev scale.

For jointly smooth families of metrics and densities this holds because `T_p` is jointly smooth in
`p` and the point. For metrics that are only continuous, the continuity of `G_y` at a point `y₀` is
tested on smooth families indexed by the real line
(`TauCeti.Manifold.continuousAt_of_forall_smoothMetricFamily`), by the special curve lemma. Their
members are convex combinations of the metrics at `y₀` and at another point, so the metrics on `E`
stay Hermitian. As `G_y` is determined by `g_y` and `h_y`, these smooth families take its given
values at the times at which the metrics are given ones. The operators `P y` are not interpolated.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_continuous_metric`: the
  powers are continuous for continuous families of metrics on `M` and `E`.
* `TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_contMDiff_metric`: the
  powers are continuous for jointly smooth families of metrics on `E` and densities.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, AMS, 1997, §2.8 (the special curve lemma).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory OpenPartialHomeomorph TopologicalSpace
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {m : ℝ}

/-! ### Transport of a strictly positive realization to another Hermitian bundle -/

section Transport

variable {μ ν : Measure M} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {hν : HasSmoothPositiveDensity (CoordinateSpace n) ν}
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [nE : ∀ x, NormedAddCommGroup (E x)]
  [iE : ∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [cE : ContinuousFiberNorm V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace V F)] [nF : ∀ x, NormedAddCommGroup (F x)]
  [iF : ∀ x, InnerProductSpace ℂ (F x)] [FiberBundle V F] [VectorBundle ℝ V F] [VectorBundle ℂ V F]
  [ContMDiffVectorBundle ∞ V F 𝓘(ℝ, CoordinateSpace n)] [cF : ContinuousFiberNorm V F]
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {t' : ι → Trivialization V (π V F)} [∀ i, MemTrivializationAtlas (t' i)]
  {hρ' : ∀ i, tsupport (ρ i) ⊆ (t' i).baseSet}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, F⟯}

/-- Let `G : Γ(E) ≃ Γ(F)` act fibrewise and satisfy `‖G u‖² = w ‖u‖²`, and let `ν = w μ`. If the
realization `A` of `P` in `L²(E, ν)` is a strictly positive self-adjoint operator with compact
resolvent, so is the realization `B` of `Q = G P G⁻¹` in `L²(F, μ)`, and `B^{-s} G u = G v` only if
`A^{-s} u = v`. `G` extends to a unitary, so this is
`exists_isSelfAdjoint_sectionChartSobolevRealization_and_toLp_eq_negPow_of_apply_toLp_eq` in
`TauCeti`. -/
private theorem exists_isSelfAdjoint_sectionChartSobolevRealization_and_toLp_eq_negPow_of_norm_sq_eq
    (G : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, F⟯)
    {Φ : ∀ x, E x →ₗ[ℂ] F x} (hGΦ : ∀ u x, G u x = Φ x (u x))
    {w : M → ℝ} (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hνw : ν = μ.withDensity fun x ↦ ENNReal.ofReal (w x))
    (hG : ∀ u x, ‖G u x‖ ^ 2 = w x * ‖u x‖ ^ 2) (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hPQ : ∀ u, Q (G u) = G (P u))
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
    (h : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).HasCompactResolvent)
    (hpos : ∀ f : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain, 0 ≤ RCLike.re ⟪sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
        b hψ hρψ P hm f, (f : LpSection ℂ V E 2 ν)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).ker = ⊥) (s : ℝ≥0) :
    let B := sectionChartSobolevRealization hμ he ψ t' ρ hρ' b hψ hρψ he ψ t' ρ hρ' b hψ hρψ Q hm
    ∃ (hB : IsSelfAdjoint B) (h' : B.HasCompactResolvent),
      (∀ f : B.domain, 0 ≤ RCLike.re ⟪B f, (f : LpSection ℂ V F 2 μ)⟫_ℂ) ∧ B.ker = ⊥ ∧
      ∀ u v, ContMDiffSection.toLp 2 μ (G v) =
          B.negPow hB h' s (ContMDiffSection.toLp 2 μ (G u)) →
        ContMDiffSection.toLp 2 ν v =
          (sectionChartSobolevRealization hν he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
            hm).negPow hA h s (ContMDiffSection.toLp 2 ν u) := by
  -- `G` extends to a unitary `U : L²(E, ν) ≃ L²(F, μ)`.
  let U : LpSection ℂ V E 2 ν ≃ₗᵢ[ℂ] LpSection ℂ V F 2 μ :=
    G.extendOfIsometry (ContMDiffSection.toLp 2 ν) (ContMDiffSection.toLp 2 μ)
      (ContMDiffSection.denseRange_toLp 2 ν ENNReal.ofNat_ne_top)
      (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
      fun u ↦ LpSection.norm_toLp_eq_norm_toLp_of_norm_sq_eq hw hw₀ hνw (hG u)
  exact exists_isSelfAdjoint_sectionChartSobolevRealization_and_toLp_eq_negPow_of_apply_toLp_eq U G
    (mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq (G := G.toLinearMap) hGΦ)
    (symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq hGΦ)
    (LinearEquiv.extendOfIsometry_eq G _ _ _ _ _) hP hQ hPQ hA h hpos hker s

end Transport

/-! ### Families of Hermitian metrics and densities -/

section Family

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}

section MetricChange

/-! ### The change of metric on sections -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

omit [VectorBundle ℂ V E] in
/-- For jointly smooth families of `i`-invariant metrics `h_p` and of positive functions `w_p`, and
a fixed `i`-invariant metric `k`, the sections `√w_p T_p u` and `(√w_p)⁻¹ T_p⁻¹ u` are jointly
smooth for every smooth section `u`, where `T_p` is the canonical transport from `h_p` to `k`. -/
private theorem contMDiff_sqrt_smul_complexMetricChangeBetween
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {h : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
    (k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hI : ∀ p x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
    (hh : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))
    {w : Q → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : Q × M ↦ w q.1 q.2)
    (hw₀ : ∀ p x, 0 < w p x) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
        (fun q : Q × M ↦ TotalSpace.mk' V q.2
          (√(w q.1 q.2) • (h q.1).complexMetricChangeBetween k (hI q.1) hk q.2 (u q.2))) ∧
      ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
        fun q : Q × M ↦ TotalSpace.mk' V q.2
          ((√(w q.1 q.2))⁻¹ •
            ((h q.1).complexMetricChangeBetween k (hI q.1) hk q.2).symm (u q.2)) := by
  have hr : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : Q × M ↦ √(w q.1 q.2) :=
    hw.sqrt fun q ↦ (hw₀ q.1 q.2).ne'
  exact ⟨hr.smul_totalSpace
      ((ContMDiffRiemannianMetric.contMDiff_complexMetricChangeBetween k hI hk hh).clm_bundle_apply
        (u.contMDiff.comp contMDiff_snd)),
    (hr.inv₀ fun q ↦ (Real.sqrt_pos.2 (hw₀ q.1 q.2)).ne').smul_totalSpace
      ((ContMDiffRiemannianMetric.contMDiff_complexMetricChangeBetween_symm k hI hk
        hh).clm_bundle_apply (u.contMDiff.comp contMDiff_snd))⟩

/-- For `i`-invariant metrics `h` and `k` on `E` and a smooth positive function `w`, the operator
`G = √w T` on the smooth sections of `E`, where `T` is the canonical transport from `h` to `k`. It
satisfies `k(G u, G u) = w h(u, u)`. -/
private def metricChangeSection (h k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hI : ∀ x (v v' : E x), h.inner x (Complex.I • v) (Complex.I • v') = h.inner x v v')
    (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
    (w : M → ℝ) (hw : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ w) (hw₀ : ∀ x, 0 < w x) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
  -- The case of families that do not depend on the parameter, which is taken in `ℝ`.
  have H (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :=
    contMDiff_sqrt_smul_complexMetricChangeBetween (Q := ℝ) (h := fun _ ↦ h) k (fun _ ↦ hI) hk
      (h.contMDiff.comp contMDiff_snd) (hw.comp contMDiff_snd) (fun _ ↦ hw₀) u
  have hslice : ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, CoordinateSpace n)) ∞
      fun x : M ↦ ((0 : ℝ), x) := contMDiff_const.prodMk contMDiff_id
  have hr₀ (x : M) : √(w x) ≠ 0 := (Real.sqrt_pos.2 (hw₀ x)).ne'
  let T := h.complexMetricChangeBetween k hI hk
  { toFun := fun u ↦ ⟨fun x ↦ √(w x) • T x (u x), (H u).1.comp hslice⟩
    invFun := fun u ↦ ⟨fun x ↦ (√(w x))⁻¹ • (T x).symm (u x), (H u).2.comp hslice⟩
    map_add' := fun u v ↦ ContMDiffSection.ext fun x ↦ by simp
    map_smul' := fun a u ↦ ContMDiffSection.ext fun x ↦ by
      simpa using smul_comm (√(w x)) a (T x (u x))
    left_inv := fun u ↦ ContMDiffSection.ext fun x ↦
      ((T x).symm.toLinearMap.map_smul_of_tower _ _).symm.trans <| by simp [hr₀ x]
    right_inv := fun u ↦ ContMDiffSection.ext fun x ↦
      ((T x).toLinearMap.map_smul_of_tower _ _).symm.trans <| by simp [hr₀ x] }

variable {h k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
  (hI : ∀ x (v v' : E x), h.inner x (Complex.I • v) (Complex.I • v') = h.inner x v v')
  (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
  {w : M → ℝ} (hw : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ w) (hw₀ : ∀ x, 0 < w x)

/-- The operator `G = √w T` acts fibrewise by complex-linear maps. -/
private theorem metricChangeSection_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    metricChangeSection h k hI hk w hw hw₀ u x =
      ((√(w x) : ℂ) • (h.complexMetricChangeBetween k hI hk x : E x →ₗ[ℂ] E x)) (u x) :=
  (Complex.coe_smul (√(w x)) _).symm

private theorem inner_metricChangeSection (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    k.inner x (metricChangeSection h k hI hk w hw hw₀ u x)
      (metricChangeSection h k hI hk w hw hw₀ u x) = w x * h.inner x (u x) (u x) := by
  have := Real.mul_self_sqrt (hw₀ x).le
  simp [metricChangeSection_apply, ← mul_assoc, this]

end MetricChange

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- For jointly smooth families of `i`-invariant metrics `h_p` and of positive functions `w_p`, the
extensions of the changes of metric `√w_p T_p` to each Sobolev space depend continuously on `p`. -/
private theorem continuous_sectionChartSobolevExtension_metricChangeSection
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {h : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
    (k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hI : ∀ p x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
    (hh : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))
    {w : Q → M → ℝ} (hw' : ∀ p, ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ (w p))
    (hw : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : Q × M ↦ w q.1 q.2)
    (hw₀ : ∀ p x, 0 < w p x) (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (r : ℝ) :
    Continuous fun p ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (metricChangeSection (h p) k (hI p) hk (w p) (hw' p) (hw₀ p)).toLinearMap r r :=
  letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  letI := k.complexInnerProductSpace hk
  continuous_sectionChartSobolevExtension_of_map_smul
    (G := fun p ↦ (metricChangeSection (h p) k (hI p) hk (w p) (hw' p) (hw₀ p)).toLinearMap)
    (fun p ↦ ContMDiffSection.map_smul_of_apply_eq
      (metricChangeSection_apply (hI p) hk (hw' p) (hw₀ p)))
    (fun u ↦ (contMDiff_sqrt_smul_complexMetricChangeBetween k hI hk hh hw hw₀ u).1) hψ hρψ le_rfl

namespace IsSectionClassicalElliptic

/-- **Powers of elliptic operators and changes of metric.** The metrics `h y` and densities `w y μ`
may vary arbitrarily with `y` in a topological space, provided that the changes of metric
`√w_y T_y`, where `T_y` is the canonical transport from `h y` to a fixed metric `k`, are continuous
in `y` on the Sobolev scale. Then the extensions of the spectral powers of `P y` are. -/
private theorem exists_continuous_negPow_posPow_of_continuous_metricChangeSection
    {Y : Type*} [TopologicalSpace Y]
    {h : Y → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
    (k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hI : ∀ y x (v v' : E x), (h y).inner x (Complex.I • v) (Complex.I • v') = (h y).inner x v v')
    (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
    {μ : Measure M} [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {w : Y → M → ℝ} (hw : ∀ y, ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ (w y))
    (hw₀ : ∀ y x, 0 < w y x)
    (hcG : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (metricChangeSection (h y) k (hI y) hk (w y) (hw y) (hw₀ y)).toLinearMap r r)
    {ν : Y → Measure M} [∀ y, IsFiniteMeasure (ν y)]
    {hν : ∀ y, HasSmoothPositiveDensity (CoordinateSpace n) (ν y)}
    (hwν : ∀ y, ν y = μ.withDensity fun x ↦ ENNReal.ofReal (w y x))
    (hm : 0 < m)
    {P : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y))
    (hPc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hA : ∀ y,
      letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩
      letI := (h y).complexInnerProductSpace (hI y)
      letI := (h y).continuousFiberNorm_complexInnerProductSpace (hI y)
      let A := sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
        hm.le
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧
        (∀ f : A.domain, 0 ≤ RCLike.re ⟪A f, (f : LpSection ℂ V E 2 (ν y))⟫_ℂ) ∧ A.ker = ⊥)
    (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y,
        letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩
        letI := (h y).complexInnerProductSpace (hI y)
        letI := (h y).continuousFiberNorm_complexInnerProductSpace (hI y)
        let A := sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (P y) hm.le
        (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ContMDiffSection.toLp 2 (ν y) v =
              A.negPow (hA y).1 (hA y).2.1 s (ContMDiffSection.toLp 2 (ν y) u) →
            L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ∃ hu : ContMDiffSection.toLp 2 (ν y) u ∈ (A.posPow (hA y).1 (hA y).2.1 s).domain,
          ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            A.posPow (hA y).1 (hA y).2.1 s ⟨_, hu⟩ = ContMDiffSection.toLp 2 (ν y) v →
            (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  -- The fibre norms and Hermitian inner products of the metrics `h y` and `k`.
  let nh (y : Y) (x : M) : NormedAddCommGroup (E x) :=
    letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩; inferInstance
  let ih (y : Y) := (h y).complexInnerProductSpace (hI y)
  have ch (y : Y) := (h y).continuousFiberNorm_complexInnerProductSpace (hI y)
  let nk (x : M) : NormedAddCommGroup (E x) :=
    letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩; inferInstance
  let ik := k.complexInnerProductSpace hk
  have ck := k.continuousFiberNorm_complexInnerProductSpace hk
  -- The operators `G y` carry the metric `h y` and the density `w y μ` to `k` and `μ`.
  let G (y : Y) := metricChangeSection (h y) k (hI y) hk (w y) (hw y) (hw₀ y)
  have hGΦ (y : Y) := metricChangeSection_apply (hI y) hk (hw y) (hw₀ y)
  have hG (y : Y) := mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (G := (G y).toLinearMap) (hGΦ y)
  have hG' (y : Y) := symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq (hGΦ y)
  -- The realizations `B y` of the `G P G⁻¹` in `L²(E, k, μ)` inherit the hypotheses on `A y`.
  have hB (y : Y) :=
    exists_isSelfAdjoint_sectionChartSobolevRealization_and_toLp_eq_negPow_of_norm_sq_eq
    (nE := nh y) (iE := ih y) (cE := ch y) (nF := nk) (iF := ik) (cF := ck)
    (hμ := hμ) (hρ' := hρ) (G y) (hGΦ y) (w := w y) (hw y).continuous.measurable
    (fun x ↦ (hw₀ y x).le) (hwν y)
    (fun u x ↦ by rw [k.norm_sq, (h y).norm_sq, inner_metricChangeSection]) hm.le (hP y)
    (conj_mem_sectionClassicalPseudodifferentialOperators (hP y) (G y) (hG y) (hG' y))
    (fun u ↦ by rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply])
    (hA y).1 (hA y).2.1 (hA y).2.2.1 (hA y).2.2.2 s
  choose hB₁ hB₂ hB₃ hB₄ hB₅ using hB
  choose L hL _ using fun y ↦ show ∃! L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m), _ from
    letI := nh y; letI := ih y; letI := ch y
    (hPe y).existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y).1 (hA y).2.1 (hA y).2.2.1 (hA y).2.2.2 (hP y) s r
  -- An extension of `A_y^{-s}` extends the conjugated power `G⁻¹ B_y^{-s} G`.
  have hLc : Continuous fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m)) := by
    let := nk; let := ik; have := ck
    -- Stated separately, as the kernel is slow to compare the two structures in the application.
    have hLB (y : Y) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (huv : ContMDiffSection.toLp 2 μ (G y v) =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            ((G y).conj (P y)) hm.le).negPow (hB₁ y) (hB₂ y) s
            (ContMDiffSection.toLp 2 μ (G y u))) :
        (L y : _ →L[ℂ] _) (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v :=
      (hL y).1 u v (hB₅ y u v huv)
    exact continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj hm hG hG' hB₁ hB₂
      hB₃ hB₄ hP hPe hPc hcG s r _ hLB
  exact ⟨L, fun y ↦ ⟨(hL y).1, fun u ↦ ⟨_, (hL y).2 u⟩⟩, hLc,
    (hLc.clm_inverse fun y ↦ ContinuousLinearMap.isInvertible_equiv).congr fun y ↦
      ContinuousLinearMap.inverse_equiv (L y)⟩

/-- **Powers of elliptic operators for a smooth family of Hermitian metrics.** On a compact manifold
`M`, let `h_p` be a family of Hermitian metrics on a complex bundle `E`, given by their real parts,
and `w_p` a family of positive functions, both indexed by a real normed space and jointly smooth in
`p` and the point. Let `c : Y → Q` be continuous and `ν y = w_{c y} μ`. Let `P y` be elliptic
classical pseudodifferential operators of order `m > 0` on the smooth sections of `E` whose
extensions `H^r(M; E) → H^{r - m}(M; E)` depend continuously on `y` in the operator norm for every
real `r`, and suppose that the realization `A` of `P y` in `L²(E, h_{c y}, ν y)`, with domain
`H^m(M; E)`, is a strictly positive self-adjoint operator with compact resolvent. For all real
`s ≥ 0` and `r` there are isomorphisms `L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the
spectral powers `A^{-s}` from smooth sections and whose inverses extend `A^s`, the domain of which
contains the smooth sections, and both `L y` and `(L y)⁻¹` depend continuously on `y` in the
operator norm. -/
theorem exists_continuous_negPow_posPow_of_contMDiff_metric
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {h : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
    (hI : ∀ p x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hh : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))
    {μ : Measure M} [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    {w : Q → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : Q × M ↦ w q.1 q.2)
    (hw₀ : ∀ p x, 0 < w p x)
    {Y : Type*} [TopologicalSpace Y] {c : Y → Q} (hc : Continuous c)
    {ν : Y → Measure M} [∀ y, IsFiniteMeasure (ν y)]
    {hν : ∀ y, HasSmoothPositiveDensity (CoordinateSpace n) (ν y)}
    (hwν : ∀ y, ν y = μ.withDensity fun x ↦ ENNReal.ofReal (w (c y) x))
    (hm : 0 < m)
    {P : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y))
    (hPc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hA : ∀ y,
      letI : RiemannianBundle E := ⟨(h (c y)).toRiemannianMetric⟩
      letI := (h (c y)).complexInnerProductSpace (hI (c y))
      letI := (h (c y)).continuousFiberNorm_complexInnerProductSpace (hI (c y))
      let A := sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y)
        hm.le
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧
        (∀ f : A.domain, 0 ≤ RCLike.re ⟪A f, (f : LpSection ℂ V E 2 (ν y))⟫_ℂ) ∧ A.ker = ⊥)
    (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y,
        letI : RiemannianBundle E := ⟨(h (c y)).toRiemannianMetric⟩
        letI := (h (c y)).complexInnerProductSpace (hI (c y))
        letI := (h (c y)).continuousFiberNorm_complexInnerProductSpace (hI (c y))
        let A := sectionChartSobolevRealization (hν y) he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (P y) hm.le
        (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ContMDiffSection.toLp 2 (ν y) v =
              A.negPow (hA y).1 (hA y).2.1 s (ContMDiffSection.toLp 2 (ν y) u) →
            L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ∃ hu : ContMDiffSection.toLp 2 (ν y) u ∈ (A.posPow (hA y).1 (hA y).2.1 s).domain,
          ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            A.posPow (hA y).1 (hA y).2.1 s ⟨_, hu⟩ = ContMDiffSection.toLp 2 (ν y) v →
            (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) :=
  have hw' (p : Q) : ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ (w p) :=
    hw.comp (contMDiff_const.prodMk contMDiff_id)
  exists_continuous_negPow_posPow_of_continuous_metricChangeSection (h 0) (fun y ↦ hI (c y)) (hI 0)
    hμ (fun y ↦ hw' (c y)) (fun y ↦ hw₀ (c y))
    (fun r ↦ (continuous_sectionChartSobolevExtension_metricChangeSection (h 0) hI (hI 0) hh hw' hw
      hw₀ hψ hρψ r).comp hc) hwν hm hP hPe hPc hA s r

section ContinuousMetric

/-! ### Metrics that are only continuous in the parameter -/

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
private theorem contMDiff_infty_relativeVolumeDensity
    (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ (g.relativeVolumeDensity g') :=
  have : IsManifold 𝓘(ℝ, CoordinateSpace n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M)
  ContMDiffRiemannianMetric.contMDiff_relativeVolumeDensity g g' le_rfl le_rfl

variable {Y : Type*} [TopologicalSpace Y]
  {g : Y → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _)}
  {h : Y → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}
  (hI : ∀ y x (v v' : E x), (h y).inner x (Complex.I • v) (Complex.I • v') = (h y).inner x v v')
  {ι₁ : Type*} (e₁ : ι₁ → Trivialization
    (symmetricBilinearMaps ℝ (CoordinateSpace n) ℝ)
    (π (symmetricBilinearMaps ℝ (CoordinateSpace n) ℝ)
      (fun x : M ↦ symmetricBilinearMaps ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) ℝ)))
  [∀ i, MemTrivializationAtlas (e₁ i)]
  (U₁ : ι₁ → Opens M) (hU₁ : ∀ i, (U₁ i : Set M) ⊆ (e₁ i).baseSet) (hcover₁ : ∀ x, ∃ i, x ∈ U₁ i)
  (hg : letI := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₁ U₁ hU₁
    Continuous g)
  {ι₂ : Type*} (e₂ : ι₂ → Trivialization (symmetricBilinearMaps ℝ V ℝ)
    (π (symmetricBilinearMaps ℝ V ℝ) (fun x ↦ symmetricBilinearMaps ℝ (E x) ℝ)))
  [∀ i, MemTrivializationAtlas (e₂ i)]
  (U₂ : ι₂ → Opens M) (hU₂ : ∀ i, (U₂ i : Set M) ⊆ (e₂ i).baseSet) (hcover₂ : ∀ x, ∃ i, x ∈ U₂ i)
  (hh : letI := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₂ U₂ hU₂
    Continuous h)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
include hcover₁ hg hcover₂ hh in
/-- Let the metrics `g y` on `M` and `h y` on `E` be continuous in `y` in the `C^∞` topology. The
changes of metric `√J_y T_y` from `h y` and the volume of `g y` to fixed `k` and `g₀`, where `J_y`
is the density of the volume of `g y` relative to that of `g₀`, are continuous in `y` on the Sobolev
scale. By the special curve lemma this follows from the case of jointly smooth families. -/
private theorem continuous_sectionChartSobolevExtension_metricChangeSection_of_continuous
    (g₀ : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _))
    (k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (r : ℝ) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (metricChangeSection (h y) k (hI y) hk (g₀.relativeVolumeDensity (g y))
        (contMDiff_infty_relativeVolumeDensity g₀ (g y))
        (g₀.relativeVolumeDensity_pos (g y))).toLinearMap r r := by
  let := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₁ U₁ hU₁
  let := ContMDiffRiemannianMetric.frameTopology 𝓘(ℝ, CoordinateSpace n) ∞ e₂ U₂ hU₂
  have : IsManifold 𝓘(ℝ, CoordinateSpace n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M)
  refine continuous_iff_continuousAt.2 fun y₀ ↦ Manifold.continuousAt_of_forall_smoothMetricFamily
    e₁ U₁ hU₁ hcover₁ e₂ U₂ hU₂ hcover₂ hg.continuousAt hh.continuousAt
    fun τ c θ hτ hθ₀ hθ₁ hg' hh' ↦ ?_
  have hI' (s : ℝ) (x : M) (v v' : E x) :
      ((h y₀).convexCombination (h (c s)) (θ s)).inner x (Complex.I • v) (Complex.I • v') =
        ((h y₀).convexCombination (h (c s)) (θ s)).inner x v v' := by
    simp [hI]
  -- At the times `0` and `τⱼ` the smooth family consists of the metrics at `y₀` and `c (τⱼ)`.
  have H := ((continuous_sectionChartSobolevExtension_metricChangeSection (he := he) (ψ := ψ)
    (t := t) (ρ := ρ) (hρ := hρ) (b := b) k hI' hk hh'
    (fun s ↦ contMDiff_infty_relativeVolumeDensity g₀ ((g y₀).convexCombination (g (c s)) (θ s)))
    (fun q ↦ ContMDiffRiemannianMetric.contMDiffAt_uncurry_relativeVolumeDensity
      (g := fun s ↦ (g y₀).convexCombination (g (c s)) (θ s)) (g₀.contMDiff q.2) (hg' q))
    (fun s ↦ g₀.relativeVolumeDensity_pos _) hψ hρψ r).tendsto 0).comp hτ
  simpa only [Function.comp_def, hθ₀, hθ₁, ContMDiffRiemannianMetric.convexCombination_zero,
    ContMDiffRiemannianMetric.convexCombination_one] using H

include hcover₁ hg hcover₂ hh in
/-- **Powers of elliptic operators for a continuous family of metrics.** On a compact manifold `M`,
let `g_y` be Riemannian metrics on `M` and `h_y` Hermitian metrics on a complex bundle `E`, given by
their real parts, indexed by a topological space `Y` and continuous in `y` in the `C^∞` topologies
of covering families of smooth frames. Let `P y` be elliptic classical pseudodifferential operators
of order `m > 0` on the smooth sections of `E` whose extensions `H^r(M; E) → H^{r - m}(M; E)` depend
continuously on `y` in the operator norm for every real `r`, and suppose that the realization `A` of
`P y` in `L²(E, h_y, dV_{g_y})`, with domain `H^m(M; E)`, is a strictly positive self-adjoint
operator with compact resolvent. For all real `s ≥ 0` and `r` there are isomorphisms
`L y : H^r(M; E) ≃ H^{r + s m}(M; E)` that extend the spectral powers `A^{-s}` from smooth sections
and whose inverses extend `A^s`, the domain of which contains the smooth sections, and both `L y`
and `(L y)⁻¹` depend continuously on `y` in the operator norm. -/
theorem exists_continuous_negPow_posPow_of_continuous_metric (hm : 0 < m)
    {P : Y → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ y, P y ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : ∀ y, IsSectionClassicalElliptic m (P y))
    (hPc : ∀ r, Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (P y) r
      (r - m))
    (hA : ∀ y,
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
        ⟨(g y).toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle (CoordinateSpace n)
          (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
        instIsContinuousRiemannianBundle (g y).toContinuousRiemannianMetric
      letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩
      letI := (h y).complexInnerProductSpace (hI y)
      letI := (h y).continuousFiberNorm_complexInnerProductSpace (hI y)
      let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ
        b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le
      IsSelfAdjoint A ∧ A.HasCompactResolvent ∧
        (∀ f : A.domain, 0 ≤ RCLike.re
          ⟪A f, (f : LpSection ℂ V E 2 (riemannianVolume 𝓘(ℝ, CoordinateSpace n) M))⟫_ℂ) ∧
        A.ker = ⊥)
    (s : ℝ≥0) (r : ℝ) :
    ∃ L : Y → sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m),
      (∀ y,
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          ⟨(g y).toRiemannianMetric⟩
        letI : IsContinuousRiemannianBundle (CoordinateSpace n)
            (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
          instIsContinuousRiemannianBundle (g y).toContinuousRiemannianMetric
        letI : RiemannianBundle E := ⟨(h y).toRiemannianMetric⟩
        letI := (h y).complexInnerProductSpace (hI y)
        letI := (h y).continuousFiberNorm_complexInnerProductSpace (hI y)
        let A := sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
          hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (P y) hm.le
        let μ := riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
        (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ContMDiffSection.toLp 2 μ v =
              A.negPow (hA y).1 (hA y).2.1 s (ContMDiffSection.toLp 2 μ u) →
            L y (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v) ∧
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ∃ hu : ContMDiffSection.toLp 2 μ u ∈ (A.posPow (hA y).1 (hA y).2.1 s).domain,
          ∀ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            A.posPow (hA y).1 (hA y).2.1 s ⟨_, hu⟩ = ContMDiffSection.toLp 2 μ v →
            (L y).symm (toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) u) =
              toSectionChartSobolevSpace he ψ t ρ hρ b r v) ∧
      Continuous (fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))) ∧
      Continuous fun y ↦ ((L y).symm : sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b r) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₁⟩⟩
  · exact ⟨hY.elim, hY.elim, continuous_of_const fun y ↦ hY.elim y, continuous_of_const fun y ↦
      hY.elim y⟩
  -- The volumes `dV_y` of the metrics `g y`.
  let R (y : Y) : RiemannianBundle (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    ⟨(g y).toRiemannianMetric⟩
  have R₀ (y : Y) : letI := R y
      IsContinuousRiemannianBundle (CoordinateSpace n)
        (TangentSpace 𝓘(ℝ, CoordinateSpace n) : M → Type _) :=
    instIsContinuousRiemannianBundle (g y).toContinuousRiemannianMetric
  let ν (y : Y) : Measure M :=
    letI := R y; letI := R₀ y; riemannianVolume 𝓘(ℝ, CoordinateSpace n) M
  have (y : Y) : IsFiniteMeasure (ν y) := by
    let := R y; let := R₀ y; exact inferInstanceAs (IsFiniteMeasure (riemannianVolume _ M))
  have hν (y : Y) : HasSmoothPositiveDensity (CoordinateSpace n) (ν y) := by
    let := R y; let := R₀ y; exact hasSmoothPositiveDensity_riemannianVolume
  -- `dV_y = J_y dV_{y₁}` for the relative volume density `J_y` of `g y` with respect to `g y₁`.
  exact exists_continuous_negPow_posPow_of_continuous_metricChangeSection (h y₁) hI (hI y₁) (hν y₁)
    (fun y ↦ contMDiff_infty_relativeVolumeDensity (g y₁) (g y))
    (fun y ↦ (g y₁).relativeVolumeDensity_pos (g y))
    (continuous_sectionChartSobolevExtension_metricChangeSection_of_continuous hI e₁ U₁ hU₁ hcover₁
      hg e₂ U₂ hU₂ hcover₂ hh (g y₁) (h y₁) (hI y₁) hψ hρψ) (hν := hν)
    (fun y ↦ (g y₁).riemannianVolume_eq_withDensity_relativeVolumeDensity (g y)) hm hP hPe hPc hA
    s r

end ContinuousMetric

end IsSectionClassicalElliptic

end Family

end TauCeti
