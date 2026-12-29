/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Conj
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Unitary
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Multiplication
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.MetricChange.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.MeasureTheory.Function.LpSection.WithDensity

/-!
# Powers of continuous families of elliptic operators for a smooth family of Hermitian metrics

Let `M` be a compact manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M` with
finite-dimensional model fibre. Let `h_p` be a family of Hermitian metrics on `E` and `w_p` a family
of positive functions on `M`, indexed by a real normed space and jointly smooth in the parameter
`p` and the point. A Hermitian metric is given by its real part, a smooth Riemannian metric on the
fibres invariant under multiplication by `i`
(`Bundle.ContMDiffRiemannianMetric.complexInnerProductSpace`).

Let `y ↦ P y` be a family of elliptic classical pseudodifferential operators of order `m > 0` on
the smooth sections of `E`, continuous in `y` on the Sobolev scale, and `y ↦ c y` a continuous map
to the parameters. The Hilbert space `L²(E, h_{c y}, w_{c y} μ)` in which `P y` is realized varies
with `y`. If all the realizations are self-adjoint with compact resolvent and strictly positive,
their spectral powers of exponents `-s` and `s` extend to isomorphisms between the fixed Sobolev
spaces `H^r(M; E)` and `H^{r + s m}(M; E)`, and these depend continuously on `y` in the operator
norm (`TauCeti.IsSectionClassicalElliptic.exists_continuous_negPow_posPow_of_contMDiff_metric`).

The metric need not be constant along the family, nor be presented as the pullback of a fixed one:
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ParameterFamily.Metric` treats the
pullbacks `h(Φ_y ·, Φ_y ·)` of a fixed metric by given bundle automorphisms `Φ_y`, on copies of the
bundle. Here the bundle is not copied, and the automorphisms are constructed from the metrics.

## The argument

Let `T_p` be the canonical fibrewise isometry from `h_p` to `h_0`, which is complex-linear and
jointly smooth in `p` and the point
(`Bundle.ContMDiffRiemannianMetric.exists_contMDiff_complexLinear_isometry`). Multiplication by
`√w_p T_p` is an invertible operator `G_p` of order `0` on the smooth sections, and it extends to a
unitary from `L²(E, h_p, w_p μ)` to `L²(E, h_0, μ)`. It carries the realization of `P` to that of
`G_p P G_p⁻¹`, hence one spectral power to the other, and the conjugated powers are continuous by
`continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj` in the namespace
`TauCeti.IsSectionClassicalElliptic`.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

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
`A^{-s} u = v`. -/
private theorem isStrictlyPositive_and_toLp_eq_negPow_of_norm_sq_eq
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
  intro B
  -- `G` extends to a unitary `U : L²(E, ν) ≃ L²(F, μ)`.
  let U : LpSection ℂ V E 2 ν ≃ₗᵢ[ℂ] LpSection ℂ V F 2 μ :=
    G.extendOfIsometry (ContMDiffSection.toLp 2 ν) (ContMDiffSection.toLp 2 μ)
      (ContMDiffSection.denseRange_toLp 2 ν ENNReal.ofNat_ne_top)
      (ContMDiffSection.denseRange_toLp 2 μ ENNReal.ofNat_ne_top)
      fun u ↦ LpSection.norm_toLp_eq_norm_toLp_of_norm_sq_eq hw hw₀ hνw (hG u)
  have hU (u) : U (ContMDiffSection.toLp 2 ν u) = ContMDiffSection.toLp 2 μ (G u) :=
    LinearEquiv.extendOfIsometry_eq G _ _ _ _ _ u
  have hG₀ := mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (G := G.toLinearMap) hGΦ
  have hG₀' := symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq hGΦ
  have hB : IsSelfAdjoint B :=
    isSelfAdjoint_sectionChartSobolevRealization_of_apply_toLp_eq U G hG₀ hG₀' hU hP hQ hPQ hA
  have h' : B.HasCompactResolvent :=
    hasCompactResolvent_sectionChartSobolevRealization_of_apply_toLp_eq
      U.toContinuousLinearEquiv G hG₀ hG₀' hU hP hQ hPQ h
  refine ⟨hB, h',
    re_inner_sectionChartSobolevRealization_nonneg_of_apply_toLp_eq U G hG₀ hG₀' hU hP hQ hPQ hpos,
    ker_sectionChartSobolevRealization_eq_bot_of_apply_toLp_eq
      U.toContinuousLinearEquiv G hG₀ hG₀' hU hP hQ hPQ hker, fun u v huv ↦ U.injective ?_⟩
  have hcomm := congr($(comp_negPow_sectionChartSobolevRealization_of_apply_toLp_eq U G hG₀ hG₀' hU
    hP hQ hPQ (hA := hA) (h := h) (hB := hB) (h' := h') s) (ContMDiffSection.toLp 2 ν u))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm
  rw [hcomm, hU, hU, huv]

end Transport

/-! ### Families of Hermitian metrics and densities -/

section Family

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {h : Q → ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E}

section FibreStructure

variable (k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')

/-- The norms of a metric `k` on the fibres of `E`. -/
private abbrev fibreNorm (x : M) : NormedAddCommGroup (E x) :=
  letI : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  inferInstance

/-- The Hermitian inner products with real part `k` on the fibres of `E`. -/
private abbrev fibreInner (x : M) : letI := fibreNorm k x; InnerProductSpace ℂ (E x) :=
  k.complexInnerProductSpace hk x

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
include hk in
private theorem continuousFiberNorm_fibreNorm :
    letI := fibreNorm k; letI := fibreInner k hk; ContinuousFiberNorm V E := by
  let := fibreNorm k
  let := fibreInner k hk
  exact .of_isContMDiffRiemannianBundle_rclikeToReal
    (k.isContMDiffRiemannianBundle_complexInnerProductSpace hk)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℂ V]
  [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem norm_sq_fibreNorm (x : M) (v : E x) :
    letI := fibreNorm k x; ‖v‖ ^ 2 = k.inner x v v := by
  let : RiemannianBundle E := ⟨k.toRiemannianMetric⟩
  exact (real_inner_self_eq_norm_sq v).symm

end FibreStructure

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- For jointly smooth families of `i`-invariant metrics `h_p` and of positive functions `w_p`,
there are invertible operators `G p` on the smooth sections of `E`, acting fibrewise by
complex-linear maps, with `k(G p u, G p u) = w_p h_p(u, u)` for a fixed metric `k`, such that
`G p u` is jointly smooth for every smooth section `u`. -/
private theorem exists_linearEquiv_inner_eq_mul
    (hI : ∀ p x (v v' : E x), (h p).inner x (Complex.I • v) (Complex.I • v') = (h p).inner x v v')
    (hh : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n))
      (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun q : Q × M ↦ TotalSpace.mk' (V →L[ℝ] V →L[ℝ] ℝ)
        (E := fun x ↦ E x →L[ℝ] E x →L[ℝ] ℝ) q.2 ((h q.1).inner q.2)))
    (k : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hk : ∀ x (v v' : E x), k.inner x (Complex.I • v) (Complex.I • v') = k.inner x v v')
    {w : Q → M → ℝ}
    (hw : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : Q × M ↦ w q.1 q.2)
    (hw₀ : ∀ p x, 0 < w p x) :
    ∃ (G : Q → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (Φ : Q → ∀ x, E x →ₗ[ℂ] E x), (∀ p u x, G p u x = Φ p x (u x)) ∧
      (∀ p u x, k.inner x (G p u x) (G p u x) = w p x * (h p).inner x (u x) (u x)) ∧
      ∀ u, ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V))
        ∞ fun q : Q × M ↦ TotalSpace.mk' V q.2 (G q.1 u q.2) := by
  obtain ⟨T, hT, hTs, hTs'⟩ := ContMDiffRiemannianMetric.exists_contMDiff_complexLinear_isometry
    k hk hI hh
  have hr : ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ) ∞ fun q : Q × M ↦ √(w q.1 q.2) :=
    hw.sqrt fun q ↦ (hw₀ q.1 q.2).ne'
  have hr₀ (p : Q) (x : M) : √(w p x) ≠ 0 := (Real.sqrt_pos.2 (hw₀ p x)).ne'
  have hslice (p : Q) : ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) ∞
      fun x : M ↦ (p, x) := contMDiff_const.prodMk contMDiff_id
  -- `G p` is `√w_p T_p`, with inverse `(√w_p)⁻¹ T_p⁻¹`.
  have hG (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
        fun q : Q × M ↦ TotalSpace.mk' V q.2 (√(w q.1 q.2) • T q.1 q.2 (u q.2)) :=
    hr.smul_totalSpace (hTs.clm_bundle_apply (u.contMDiff.comp contMDiff_snd))
  have hG' (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ContMDiff (𝓘(ℝ, Q).prod 𝓘(ℝ, CoordinateSpace n)) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
        fun q : Q × M ↦ TotalSpace.mk' V q.2 ((√(w q.1 q.2))⁻¹ • (T q.1 q.2).symm (u q.2)) :=
    (hr.inv₀ fun q ↦ hr₀ q.1 q.2).smul_totalSpace
      (hTs'.clm_bundle_apply (u.contMDiff.comp contMDiff_snd))
  refine ⟨fun p ↦
    { toFun := fun u ↦ ⟨fun x ↦ √(w p x) • T p x (u x), (hG u).comp (hslice p)⟩
      invFun := fun u ↦ ⟨fun x ↦ (√(w p x))⁻¹ • (T p x).symm (u x), (hG' u).comp (hslice p)⟩
      map_add' := fun u v ↦ ContMDiffSection.ext fun x ↦ by simp
      map_smul' := fun a u ↦ ContMDiffSection.ext fun x ↦ by
        simpa using smul_comm (√(w p x)) a (T p x (u x))
      left_inv := fun u ↦ ContMDiffSection.ext fun x ↦
        ((T p x).symm.toLinearMap.map_smul_of_tower _ _).symm.trans <| by simp [hr₀ p x]
      right_inv := fun u ↦ ContMDiffSection.ext fun x ↦
        ((T p x).toLinearMap.map_smul_of_tower _ _).symm.trans <| by simp [hr₀ p x] },
    fun p x ↦ (√(w p x) : ℂ) • (T p x : E x →ₗ[ℂ] E x), fun p u x ↦ ?_, fun p u x ↦ ?_, hG⟩
  · simp
  · have := Real.mul_self_sqrt (hw₀ p x).le
    simp [hT, ← mul_assoc, this]

namespace IsSectionClassicalElliptic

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
      letI : ContinuousFiberNorm V E := .of_isContMDiffRiemannianBundle_rclikeToReal
        ((h (c y)).isContMDiffRiemannianBundle_complexInnerProductSpace (hI (c y)))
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
        letI : ContinuousFiberNorm V E := .of_isContMDiffRiemannianBundle_rclikeToReal
          ((h (c y)).isContMDiffRiemannianBundle_complexInnerProductSpace (hI (c y)))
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
  let nh (p : Q) := fibreNorm (h p)
  let ih (p : Q) := fibreInner (h p) (hI p)
  have ch (p : Q) := continuousFiberNorm_fibreNorm (h p) (hI p)
  -- The operators `G p` carry the metric `h p` and the density `w p μ` to `h 0` and `μ`.
  obtain ⟨G, Φ, hGΦ, hGh, hGs⟩ := exists_linearEquiv_inner_eq_mul hI hh (h 0) (hI 0) hw hw₀
  have hG (y : Y) := mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (G := (G (c y)).toLinearMap) (hGΦ (c y))
  have hG' (y : Y) := symm_mem_sectionClassicalPseudodifferentialOperators_zero_of_apply_eq
    (hGΦ (c y))
  have hcG (r : ℝ) : Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b
      (G (c y)).toLinearMap r r :=
    letI := nh 0; letI := ih 0
    (continuous_sectionChartSobolevExtension_of_map_smul (G := fun p ↦ (G p).toLinearMap)
      (fun p ↦ ContMDiffSection.map_smul_of_apply_eq (hGΦ p)) hGs hψ hρψ le_rfl).comp hc
  -- The realizations `B y` of the `G P G⁻¹` in `L²(E, h 0, μ)` inherit the hypotheses on `A y`.
  have hB (y : Y) := isStrictlyPositive_and_toLp_eq_negPow_of_norm_sq_eq (nE := nh (c y))
    (iE := ih (c y)) (cE := ch (c y)) (nF := nh 0) (iF := ih 0) (cF := ch 0) (hμ := hμ)
    (hρ' := hρ) (G (c y)) (hGΦ (c y)) (w := w (c y))
    ((hw.comp (contMDiff_const.prodMk contMDiff_id) :
      ContMDiff 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ) ∞ (w (c y))).continuous.measurable)
    (fun x ↦ (hw₀ (c y) x).le) (hwν y)
    (fun u x ↦ by rw [norm_sq_fibreNorm, norm_sq_fibreNorm, hGh]) hm.le (hP y)
    (conj_mem_sectionClassicalPseudodifferentialOperators (hP y) (G (c y)) (hG y) (hG' y))
    (fun u ↦ by rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply])
    (hA y).1 (hA y).2.1 (hA y).2.2.1 (hA y).2.2.2 s
  choose hB₁ hB₂ hB₃ hB₄ hB₅ using hB
  choose L hL _ using fun y ↦ show ∃! L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m), _ from
    letI := nh (c y); letI := ih (c y); letI := ch (c y)
    (hPe y).existsUnique_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hm
      (hA y).1 (hA y).2.1 (hA y).2.2.1 (hA y).2.2.2 (hP y) s r
  -- An extension of `A_y^{-s}` extends the conjugated power `G⁻¹ B_y^{-s} G`.
  have hLc : Continuous fun y ↦ (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m)) := by
    let := nh 0; let := ih 0; have := ch 0
    -- Stated separately, as the kernel is slow to compare the two structures in the application.
    have hLB (y : Y) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
        (huv : ContMDiffSection.toLp 2 μ (G (c y) v) =
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
            ((G (c y)).conj (P y)) hm.le).negPow (hB₁ y) (hB₂ y) s
            (ContMDiffSection.toLp 2 μ (G (c y) u))) :
        (L y : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
            sectionChartSobolevSpace he ψ t ρ hρ b (r + s * m))
            (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
          toSectionChartSobolevSpace he ψ t ρ hρ b (r + s * m) v :=
      (hL y).1 u v (hB₅ y u v huv)
    exact continuous_of_toSectionChartSobolevSpace_eq_of_toLp_apply_eq_negPow_conj hm hG hG' hB₁ hB₂
      hB₃ hB₄ hP hPe hPc hcG s r _ hLB
  exact ⟨L, fun y ↦ ⟨(hL y).1, fun u ↦ ⟨_, (hL y).2 u⟩⟩, hLc,
    (hLc.clm_inverse fun y ↦ ContinuousLinearMap.isInvertible_equiv).congr fun y ↦
      ContinuousLinearMap.inverse_equiv (L y)⟩

end IsSectionClassicalElliptic

end Family

end TauCeti
