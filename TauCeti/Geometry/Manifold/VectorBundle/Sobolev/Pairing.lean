/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.Sobolev.Pairing
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame

/-!
# Pairing Sobolev sections of a bundle on a compact manifold with smooth sections

Let `M` be a compact manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle of finite
rank, whose fibres carry smooth real inner products. Read sections of `E` through finitely many
cutoffs `ψᵢ` in charts `eᵢ` whose readings `ψᵢ ∘ eᵢ` on `M` add up to `1`, trivializations `tᵢ`
of `E`, smooth functions `ρᵢ` supported in their base sets and equal to `1` on `eᵢ⁻¹(supp ψᵢ)`,
and a basis `(b_k)` of the model fibre, and let `H^s(M; E)` be the Sobolev space of real order `s`
of these data (`TauCeti.sectionChartSobolevSpace`), the closure of the chart readings of the smooth
sections. Let `μ` be a finite measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume.

For a smooth section `v` of `E`, the `L²` pairing `u ↦ ∫ ⟪v, u⟫_ℂ dμ` on smooth sections, for the
complex pairing `⟪v, u⟫_ℂ = ⟪v, u⟫ - i ⟪v, i u⟫` of the fibres
(`ContMDiffSection.complexInnerSection`), is bounded in the norm of `H^s(M; E)` **for every real
order `s`**, negative orders included
(`TauCeti.exists_norm_integral_complexInnerSection_le_norm_sectionChartReading`). So it extends to a
continuous linear functional on `H^s(M; E)` (`TauCeti.sectionChartSobolevPairing`). Indeed,
`u = ∑ᵢ (ψᵢ ∘ eᵢ) u`, and over the support of `ψᵢ ∘ eᵢ`, where `ρᵢ = 1`, the section `u` is
`∑ₖ ρᵢ b_k*(tᵢ u) · ρᵢ tᵢ⁻¹ b_k`
(`Bundle.Trivialization.smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`). So `∫ ⟪v, u⟫_ℂ dμ`
is a finite sum of the scalar pairings of the smooth functions `⟪v, ρᵢ tᵢ⁻¹ b_k⟫_ℂ` with
`(ψᵢ ∘ eᵢ) ρᵢ b_k*(tᵢ u)`, and in the chart `eᵢ` such a pairing is bounded by the `H^s(ℝⁿ)` norm
of the reading `ψᵢ · (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)`
(`TauCeti.exists_norm_integral_inner_mul_cutoffPullback_le`), which is a component of the chart
readings of `u`.

These functionals are the compatibility conditions of an equation `P u = f` between bundles on the
whole Sobolev scale. If `Q : Γ(F) → Γ(E)` is a formal adjoint of an operator `P : Γ(E) → Γ(F)`
(`LinearMap.IsFormalAdjoint`) and `L : H^s(M; E) → H^t(M; F)` is a continuous extension of `P`, then
pairing with `w` after `L` is pairing with `Q w`
(`TauCeti.sectionChartSobolevPairing_comp_of_isFormalAdjoint`). In particular every `f` in the
range of `L` satisfies `⟨w, f⟩ = 0` for each smooth solution `w` of `Q w = 0`
(`TauCeti.sectionChartSobolevPairing_apply_eq_zero_of_mem_range`), also when `t` is negative and
`f` is not a section.

The pairings with smooth sections determine the elements of `H^s(M; E)`
(`TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`). For the component of index `(i, k)` of
`x ∈ H^s(M; E)` and a Schwartz function `c`, the `L²` pairing of `c` with that component is, on
smooth sections, `∫ ⟪g, ρᵢ b_k*(tᵢ u)⟫ dμ` for a smooth function `g` on `M`
(`TauCeti.exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz`). The complex-linear
functional `y ↦ conj (g x) ρᵢ(x) b_k*(tᵢ y)` on the fibre `E_x` is determined by its real part,
which is a real inner product `⟪w x, y⟫` for the smooth section `w = ∑ₗ aₗ sₗ` built from a finite
Parseval frame `(sₗ)` of `E` (`IsCompact.exists_sum_inner_smul_apply_eq`). So it is the pairing of
`x` with `w`, and these `L²` pairings with Schwartz functions separate the points of `H^s(ℝⁿ)`
(`BesselPotentialSpace.eq_zero_of_forall_inner_toLp_eq_zero`). This needs no compatibility of the
inner products with multiplication by `i`; that compatibility, which makes `⟪v, u⟫_ℂ` a Hermitian
metric, is only used for the conjugate-linearity of the pairing in `v`
(`TauCeti.sectionChartSobolevPairing_smul`).

This is the bundle form of the pairing `TauCeti.chartSobolevPairing` of the Sobolev spaces of
functions.

## Main definitions

* `TauCeti.sectionChartSobolevPairing μ he ψ t ρ hρ b v s`: the continuous linear functional on
  `H^s(M; E)` extending `u ↦ ∫ ⟪v, u⟫_ℂ dμ`.
* `TauCeti.sectionChartSobolevPairingₛₗ`: the pairing `v ↦ ⟨v, ·⟩`, bundled as a conjugate-linear
  map into the continuous linear functionals on `H^s(M; E)`, for Hermitian fibres.

## Main results

* `TauCeti.exists_norm_integral_complexInnerSection_le_norm_sectionChartReading`:
  `|∫ ⟪v, u⟫_ℂ dμ| ≤ C ‖u‖_{H^s(M; E)}`.
* `TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace`: on smooth sections the pairing is
  `∫ ⟪v, u⟫_ℂ dμ`.
* `TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace_eq_integral_inner`: for Hermitian
  fibres, this is the integral `∫ ⟪v, u⟫_ℂ dμ` of the Hermitian inner products.
* `TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff`: the pairing of
  a smooth section with itself vanishes only for the zero section.
* `TauCeti.sectionChartSobolevPairing_comp_sectionChartSobolevInclusion`: the pairings of the
  different orders agree along the inclusions `H^s(M; E) ⊆ H^r(M; E)`.
* `TauCeti.sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection`:
  for Hermitian fibres, the pairing of order `0` is the `L²(E, μ)` inner product, through
  `H⁰(M; E) ≃ L²(E, μ)`.
* `TauCeti.eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero`: for
  Hermitian fibres, a smooth section pairing to zero with itself is zero.
* `TauCeti.sectionChartSobolevPairing_comp_of_isFormalAdjoint`: transposition of an operator with a
  formal adjoint.
* `TauCeti.sectionChartSobolevPairing_apply_eq_zero_of_mem_range`: the range of an extension of `P`
  is annihilated by the pairings with the kernel of the formal adjoint.
* `TauCeti.eq_of_forall_sectionChartSobolevPairing_eq`: an element of `H^s(M; E)` is determined by
  its pairings with smooth sections.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles on compact manifolds and the pairing of `H^s` with
  `H^{-s}`).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §6, pp. 517–519 (the cokernel of an elliptic operator through its formal adjoint).
-/

public section

noncomputable section

open Bundle Set MeasureTheory OpenPartialHomeomorph ComplexConjugate
open ContMDiffSection (complexInnerSection complexInnerSection_apply integrable_complexInnerSection)
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace InnerProductSpace
  RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [MeasurableSpace M] {μ : Measure M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-! ### The bound -/

section Bound

variable [BorelSpace M] [IsFiniteMeasure μ]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The complex pairing in charts and frames.** If the readings `Ψᵢ = ψᵢ ∘ eᵢ` of the cutoffs add
up to `1` and `ρᵢ = 1` on the support of `Ψᵢ`, then `⟪v, u⟫_ℂ` is the sum over `i` and `k` of
`⟪v, ρᵢ tᵢ⁻¹ b_k⟫_ℂ Ψᵢ ρᵢ b_k*(tᵢ u)`, written as scalar pairings. -/
private theorem complexInnerSection_apply_eq_sum
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (v u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    complexInnerSection v u x = ∑ ik : ι × κ,
      ⟪ContMDiffMap.conj (complexInnerSection v
          ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2))) x,
        ((e ik.1).cutoffPullback (he ik.1) (ψ ik.1) 1 x : ℂ) *
          (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u x⟫_ℂ
    := by
  -- `ρᵢ = 1` wherever `Ψᵢ = ψᵢ ∘ eᵢ` does not vanish.
  have hΨρ (i : ι) (x : M) (hx : (e i).cutoffPullback (he i) (ψ i) 1 x ≠ 0) : ρ i x = 1 := by
    obtain ⟨y, hy, rfl⟩ :=
      (e i).tsupport_cutoffPullback_subset (he i) (ψ i) 1 (subset_tsupport _ hx)
    exact hρψ i y hy
  -- `u = ∑ᵢ Ψᵢ u`, and `Ψᵢ u` expands in the cut-off frame of `tᵢ`.
  have hu : u = ∑ i, ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1) • u := by
    rw [← Finset.sum_smul]
    ext y
    rw [ContMDiffSection.smul_apply_of_normedAlgebra]
    simp [← Complex.ofReal_sum, hψ y]
  conv_lhs => rw [hu]
  simp only [map_sum, ContMDiffMap.coe_sum, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(t i).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (ρ i) (hρ i) _ (hΨρ i) b u,
    map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContMDiffSection.complexInnerSection_smul_function_of_normedAlgebra, ContMDiffMap.coe_mul,
    Pi.mul_apply, RCLike.inner_apply, ContMDiffMap.conj_apply]
  simp only [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.ofReal_apply, RCLike.star_def, Complex.conj_conj]

/-- **The `L²` pairing is bounded in every Sobolev norm.** On a compact manifold read through
cutoffs `ψᵢ` in charts `eᵢ` whose readings on `M` add up to `1`, with trivializations `tᵢ` of `E`
and functions `ρᵢ` supported in their base sets and equal to `1` on `eᵢ⁻¹(supp ψᵢ)`, let `μ` be a
finite measure with a smooth positive density, and `v` a smooth section of `E`. For every real `s`,
negative orders included, `|∫ ⟪v, u⟫_ℂ dμ| ≤ C ‖u‖_{H^s(M; E)}` for all smooth sections `u`, the
norm being that of the chart readings of `u` in `⨁ᵢₖ H^s(ℝⁿ)`. -/
theorem exists_norm_integral_complexInnerSection_le_norm_sectionChartReading
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ C, ∀ u, ‖∫ x, complexInnerSection v u x ∂μ‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  -- The scalar pairing with `conj ⟪v, ρᵢ tᵢ⁻¹ b_k⟫_ℂ` in the chart `eᵢ`.
  choose C hC using fun ik : ι × κ ↦ exists_norm_integral_inner_mul_cutoffPullback_le (he ik.1) hμ
    (ψ ik.1) s (ContMDiffMap.conj
      (complexInnerSection v ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2))))
  refine ⟨∑ ik, |C ik|, fun u ↦ ?_⟩
  have hint (ik : ι × κ) (_ : ik ∈ Finset.univ) : Integrable (fun x ↦
      ⟪ContMDiffMap.conj (complexInnerSection v
          ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2))) x,
        ((e ik.1).cutoffPullback (he ik.1) (ψ ik.1) 1 x : ℂ) *
          (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u x⟫_ℂ)
      μ :=
    ((ContMDiffMap.contMDiff _).continuous.inner ((Complex.continuous_ofReal.comp
      ((e ik.1).cutoffPullback (he ik.1) (ψ ik.1) 1).contMDiff.continuous).mul
      (ContMDiffMap.contMDiff _).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [complexInnerSection_apply_eq_sum he ψ t ρ hρ b hψ hρψ v u]
  rw [integral_finsetSum _ hint, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ik _ ↦ (hC ik _).trans ?_)
  rw [← sectionChartReading_apply he ψ t ρ hρ b s u ik]
  exact mul_le_mul (le_abs_self _) (PiLp.norm_apply_le _ ik) (norm_nonneg _) (abs_nonneg _)

end Bound

/-! ### Complex-linear functionals on the fibres -/

omit [T2Space M] [MeasurableSpace M] [Fintype ι] [Fintype κ] in
/-- **Complex-linear functionals on the fibres as pairings.** Let `g` be a smooth function on `M`
and `(σₗ)` real Parseval frame sections of `E`, with `y = ∑ₗ ⟪σₗ x, y⟫ σₗ x` on every fibre. The
complex pairing with the smooth section `w = ∑ₗ Re (conj g · ρᵢ b_k*(tᵢ σₗ)) σₗ` is the
complex-linear functional `y ↦ conj (g x) ρᵢ(x) b_k*(tᵢ y)` on every fibre: its real part
`⟪w x, ·⟫` is the real part of that functional, which determines it. -/
private theorem exists_complexInnerSection_eq (i : ι) (k : κ) {N : ℕ}
    {σ : Fin N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hσ : ∀ x (y : E x), ∑ l, ⟪σ l x, y⟫ • σ l x = y)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ u x, complexInnerSection w u x =
      ⟪g x, (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u x⟫_ℂ := by
  set F := (t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap
  refine ⟨∑ l, (ContMDiffMap.conj g * F (σ l)).re • σ l, fun u x ↦ ?_⟩
  -- The complex-linear functional `φ y = conj (g x) ρᵢ(x) b_k*(tᵢ y)` on the fibre `E x`.
  set φ : E x →ₗ[ℂ] ℂ := (starRingEnd ℂ (g x) * (ρ i x : ℂ)) •
    ((b.coord k).toContinuousLinearMap.toLinearMap ∘ₗ
      ((t i).continuousLinearMapAt ℂ x).toLinearMap)
  have hF (r : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) : ⟪g x, F r x⟫_ℂ = φ (r x) := by
    simp [F, φ, Bundle.Trivialization.cutoffFrameCoeff_apply, RCLike.inner_apply,
      Complex.real_smul]
    ring
  -- The real inner product with `w x` is the real part of `φ`.
  have hre (y : E x) : ⟪(∑ l, (ContMDiffMap.conj g * F (σ l)).re • σ l) x, y⟫ = (φ y).re := by
    conv_rhs => rw [← hσ x y, map_sum]
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply, ContMDiffSection.smul_apply,
      sum_inner, real_inner_smul_left, Complex.re_sum, LinearMap.map_smul_of_tower,
      Complex.smul_re, smul_eq_mul, ContMDiffMap.re_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.conj_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hF, RCLike.inner_apply, mul_comm (F (σ l) x)]
    exact mul_comm (G := ℝ) _ _
  -- A complex-linear functional is determined by its real part.
  rw [hF, complexInnerSection_apply, extendRCLike_innerₗ_apply, hre, hre, map_smul, smul_eq_mul]
  apply Complex.ext <;> simp

/-! ### The pairing -/

variable [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ]

variable (μ) in
/-- The `L²` pairing `u ↦ ∫ ⟪v, u⟫_ℂ dμ` with a smooth section `v`, on the smooth sections of a
bundle over a compact manifold. -/
private def integralComplexInner (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] ℂ where
  toFun u := ∫ x, complexInnerSection v u x ∂μ
  map_add' u w := by
    simp only [map_add, ContMDiffMap.coe_add, Pi.add_apply]
    exact integral_add (integrable_complexInnerSection (.inl v.isClosed_tsupport.isCompact))
      (integrable_complexInnerSection (.inl v.isClosed_tsupport.isCompact))
  map_smul' c u := by
    simp [ContMDiffMap.complex_smul_apply, integral_const_mul]

omit [T2Space M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
private theorem integralComplexInner_apply (v u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    integralComplexInner μ v u = ∫ x, complexInnerSection v u x ∂μ :=
  rfl

variable (μ) in
/-- **The pairing of `H^s(M; E)` with a smooth section.** The continuous linear functional on the
Sobolev space `H^s(M; E)` of the charts `eᵢ`, cutoffs `ψᵢ`, trivializations `tᵢ`, functions `ρᵢ`
and basis `(b_k)` extending the `L²` pairing `u ↦ ∫ ⟪v, u⟫_ℂ dμ` with the smooth section `v`, by
continuity from the dense smooth sections (`LinearMap.extendOfNorm`). It extends the pairing when
the readings `ψᵢ ∘ eᵢ` add up to `1`, each `ρᵢ` is `1` on `eᵢ⁻¹(supp ψᵢ)` and `μ` has a smooth
positive density (`TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace`), for every real
order `s`. -/
def sectionChartSobolevPairing (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] ℂ :=
  (integralComplexInner μ v).extendOfNorm (toSectionChartSobolevSpace he ψ t ρ hρ b s)

variable {he ψ t ρ hρ b}

omit [T2Space M] in
/-- The pairing with the zero section vanishes. -/
@[simp]
theorem sectionChartSobolevPairing_zero (s : ℝ) :
    sectionChartSobolevPairing μ he ψ t ρ hρ b 0 s = 0 :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    rw [sectionChartSobolevPairing,
      LinearMap.extendOfNorm_eq (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure
        ⟨0, fun w ↦ by simp [integralComplexInner_apply, Module.Dual.extendRCLike_apply]⟩]
    simp [integralComplexInner_apply, Module.Dual.extendRCLike_apply]

variable (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

include hμ hψ hρψ

/-- On a smooth section `u`, the pairing of `H^s(M; E)` with the smooth section `v` is the `L²`
pairing `∫ ⟪v, u⟫_ℂ dμ`. -/
@[simp]
theorem sectionChartSobolevPairing_toSectionChartSobolevSpace
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevPairing μ he ψ t ρ hρ b v s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      ∫ x, complexInnerSection v u x ∂μ :=
  LinearMap.extendOfNorm_eq (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure
    (by
      obtain ⟨C, hC⟩ := exists_norm_integral_complexInnerSection_le_norm_sectionChartReading he ψ t
        ρ hρ b hμ hψ hρψ s v
      exact ⟨C, fun u ↦ by
        rw [integralComplexInner_apply, LinearMap.norm_toRangeClosure]
        exact hC u⟩) u

/-- **Uniqueness of the pairing.** A continuous linear functional on `H^s(M; E)` that is the `L²`
pairing `∫ ⟪v, u⟫_ℂ dμ` on smooth sections `u` is the pairing with `v`. -/
theorem sectionChartSobolevPairing_eq {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {s : ℝ}
    (L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] ℂ)
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      ∫ x, complexInnerSection v u x ∂μ) :
    sectionChartSobolevPairing μ he ψ t ρ hρ b v s = L :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ, hL]

/-- The pairing is additive in the smooth section. -/
theorem sectionChartSobolevPairing_add (v w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s : ℝ) :
    sectionChartSobolevPairing μ he ψ t ρ hρ b (v + w) s =
      sectionChartSobolevPairing μ he ψ t ρ hρ b v s +
        sectionChartSobolevPairing μ he ψ t ρ hρ b w s :=
  sectionChartSobolevPairing_eq hμ hψ hρψ _ fun u ↦ by
    rw [FunLike.coe_add, Pi.add_apply,
      sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ,
      sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ,
      ← integral_add (integrable_complexInnerSection (.inl v.isClosed_tsupport.isCompact))
        (integrable_complexInnerSection (.inl w.isClosed_tsupport.isCompact))]
    congr 1
    funext x
    simp only [complexInnerSection_apply, ContMDiffSection.coe_add, Pi.add_apply,
      extendRCLike_innerₗ_apply, inner_add_left]
    push_cast
    ring

/-- **The pairings of different orders agree.** For `r ≤ s`, pairing an element of `H^s(M; E)` with
a smooth section is pairing its image under the inclusion `H^s(M; E) ⊆ H^r(M; E)`. -/
theorem sectionChartSobolevPairing_comp_sectionChartSobolevInclusion
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {r s : ℝ} (h : r ≤ s) :
    (sectionChartSobolevPairing μ he ψ t ρ hρ b v r).comp
        (sectionChartSobolevInclusion he ψ t ρ hρ b h) =
      sectionChartSobolevPairing μ he ψ t ρ hρ b v s :=
  (sectionChartSobolevPairing_eq hμ hψ hρψ _ fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, LinearMap.rangeClosureMap_toRangeClosure,
      sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ]).symm

/-- **Positivity of the pairing.** The pairing of order `s` of a smooth section `v` with its own
element of `H^s(M; E)` vanishes only for `v = 0`: its real part is `∫ ‖v‖² dμ`, and `μ` is positive
on nonempty open sets. -/
theorem sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {s : ℝ} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} :
    sectionChartSobolevPairing μ he ψ t ρ hρ b v s (toSectionChartSobolevSpace he ψ t ρ hρ b s v) =
      0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ] at hv
  have hre := congrArg Complex.re hv
  rw [← RCLike.re_to_complex, ← integral_re (integrable_complexInnerSection
    (.inl v.isClosed_tsupport.isCompact))] at hre
  simp only [complexInnerSection_apply, RCLike.re_to_complex, re_extendRCLike_innerₗ,
    Complex.zero_re] at hre
  ext x
  by_contra hx
  have hc : Continuous fun y ↦ ⟪v y, v y⟫ := (v.contMDiff.inner_bundle v.contMDiff).continuous
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := μ) (x := x)
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ real_inner_self_nonneg)
    (by simpa using hx)).ne' hre

/-! ### Hermitian fibres -/

section Hermitian

variable (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)

include hE

/-- For Hermitian fibres, where multiplication by `i` preserves the inner products, the pairing is
conjugate-linear in the smooth section. -/
theorem sectionChartSobolevPairing_smul (c : ℂ) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (s : ℝ) :
    sectionChartSobolevPairing μ he ψ t ρ hρ b (c • v) s =
      conj c • sectionChartSobolevPairing μ he ψ t ρ hρ b v s :=
  sectionChartSobolevPairing_eq hμ hψ hρψ _ fun u ↦ by
    simp only [FunLike.coe_smul, Pi.smul_apply,
      sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ, smul_eq_mul,
      ← integral_const_mul]
    congr 1
    funext x
    rw [complexInnerSection_apply, complexInnerSection_apply,
      ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply,
      extendRCLike_innerₗ_smul_left (hE x)]

/-- The pairing `v ↦ ⟨v, ·⟩` with the smooth sections, bundled as a conjugate-linear map into the
continuous linear functionals on `H^s(M; E)` (`TauCeti.sectionChartSobolevPairing_add`,
`TauCeti.sectionChartSobolevPairing_smul`), for Hermitian fibres. -/
def sectionChartSobolevPairingₛₗ (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ⋆[ℂ]
      (sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] ℂ) where
  toFun v := sectionChartSobolevPairing μ he ψ t ρ hρ b v s
  map_add' v w := sectionChartSobolevPairing_add hμ hψ hρψ v w s
  map_smul' c v := sectionChartSobolevPairing_smul hμ hψ hρψ hE c v s

@[simp]
theorem sectionChartSobolevPairingₛₗ_apply (s : ℝ) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevPairingₛₗ hμ hψ hρψ hE s v =
      sectionChartSobolevPairing μ he ψ t ρ hρ b v s :=
  (rfl)

end Hermitian

/-! ### The pairings determine the elements -/

/-- The `L²` pairing of a Schwartz function `c` with the component of index `(i, k)` of an element
`x` of `H^s(M; E)` is the pairing of `x` with a smooth section of `E`. -/
private theorem exists_sectionChartSobolevPairing_eq_inner [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (s : ℝ) (ik : ι × κ) (c : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ w, ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b s,
      sectionChartSobolevPairing μ he ψ t ρ hρ b w s x =
        ⟪(SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 c).toLp,
          ((x : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) ik).toLp⟫_ℂ := by
  -- `∫ ⟪c, ψᵢ (ρᵢ b_k*(tᵢ u) ∘ eᵢ⁻¹)⟫ dy` is `∫ ⟪g, ρᵢ b_k*(tᵢ u)⟫ dμ`, a pairing with a section.
  obtain ⟨g, hg⟩ := exists_integral_inner_eq_integral_inner_cutoffPushforwardSchwartz (he ik.1) hμ
    (ψ ik.1) c
  obtain ⟨N, σ, -, hσ⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  obtain ⟨w, hw⟩ := exists_complexInnerSection_eq t ρ hρ b ik.1 ik.2
    (fun x ↦ hσ x (mem_univ x)) g
  -- The right side is continuous in `x`.
  let L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] ℂ :=
    innerSL ℂ (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 c).toLp ∘L
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) ℂ s 2).toLinearIsometry.toContinuousLinearMap
      ∘L PiLp.proj 2 _ ik ∘L (sectionChartSobolevSpace he ψ t ρ hρ b s).subtypeL
  have hL : sectionChartSobolevPairing μ he ψ t ρ hρ b w s = L :=
    sectionChartSobolevPairing_eq hμ hψ hρψ L fun u ↦ by
      simp only [L, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        LinearMap.coe_toRangeClosure, PiLp.proj_apply, sectionChartReading_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        BesselPotentialSpace.toLpₗᵢ_apply, innerSL_apply_apply, hw, hg]
      exact SchwartzMap.inner_toLp_toBesselPotentialSpaceCLM_neg s c _
  refine ⟨w, fun x ↦ ?_⟩
  rw [hL]
  simp [L]

/-- **The pairings determine the elements of `H^s(M; E)`.** On a compact manifold read through
charts, trivializations and cutoffs whose readings add up to `1`, with a finite measure `μ` having a
smooth positive density, two elements of `H^s(M; E)` with the same pairings with every smooth
section are equal, for every real order `s`. So an element `x` of `H^s(M; E)` is determined by the
functional `v ↦ ⟨v, x⟩` on smooth sections. -/
theorem eq_of_forall_sectionChartSobolevPairing_eq [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {s : ℝ}
    {x y : sectionChartSobolevSpace he ψ t ρ hρ b s}
    (h : ∀ v, sectionChartSobolevPairing μ he ψ t ρ hρ b v s x =
      sectionChartSobolevPairing μ he ψ t ρ hρ b v s y) : x = y := by
  rw [← sub_eq_zero]
  refine Subtype.ext (PiLp.ext fun ik ↦ ?_)
  -- Each component of `x - y` is orthogonal to all Schwartz functions, read in `H^{-s}(ℝⁿ)`.
  refine BesselPotentialSpace.eq_zero_of_forall_inner_toLp_eq_zero _ fun c ↦ ?_
  obtain ⟨w, hw⟩ := exists_sectionChartSobolevPairing_eq_inner (t := t) (hρ := hρ) (b := b) hμ hψ
    hρψ s ik c
  rw [← hw, map_sub, h, sub_self]

/-! ### Transposition -/

section Transpose

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {s r : ℝ}
  {L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r}

/-- **Transposition.** Let `Q : Γ(F) → Γ(E)` be a formal adjoint of an operator `P : Γ(E) → Γ(F)`
(`LinearMap.IsFormalAdjoint`, for the real inner products of the fibres), and
`L : H^s(M; E) → H^r(M; F)` a continuous extension of `P`. Then pairing `L x` with a smooth section
`w` of `F` is pairing `x` with `Q w`, for all real orders `s` and `r`. -/
theorem sectionChartSobolevPairing_comp_of_isFormalAdjoint
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u))
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (sectionChartSobolevPairing μ he' φ t' χ hχ b' w r).comp L =
      sectionChartSobolevPairing μ he ψ t ρ hρ b (Q w) s :=
  (sectionChartSobolevPairing_eq hμ hψ hρψ _ fun u ↦ by
    rw [ContinuousLinearMap.comp_apply, hL,
      sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ]
    exact (hPQ.symm.integral_complexInnerSection_eq
      (ContMDiffSection.isClosed_tsupport w).isCompact
      (ContMDiffSection.isClosed_tsupport u).isCompact).symm).symm

/-- **Compatibility conditions.** Let `Q : Γ(F) → Γ(E)` be a formal adjoint of an operator
`P : Γ(E) → Γ(F)` and `L : H^s(M; E) → H^r(M; F)` a continuous extension of `P`. Every `f` in the
range of `L` satisfies `⟨w, f⟩ = 0` for each smooth solution `w` of `Q w = 0`, for all real orders
`s` and `r`. -/
theorem sectionChartSobolevPairing_apply_eq_zero_of_mem_range
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u))
    {f : sectionChartSobolevSpace he' φ t' χ hχ b' r} (hf : f ∈ Set.range L)
    {w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hw : Q w = 0) :
    sectionChartSobolevPairing μ he' φ t' χ hχ b' w r f = 0 := by
  obtain ⟨x, rfl⟩ := hf
  rw [← ContinuousLinearMap.comp_apply,
    sectionChartSobolevPairing_comp_of_isFormalAdjoint hμ hψ hρψ hφ hχφ hPQ hL, hw]
  simp

end Transpose

end TauCeti

/-! ### The pairing for Hermitian fibres -/

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M]
  [ContinuousFiberNorm V E] in
include hμ hψ hρψ in
/-- For Hermitian fibres whose real parts `Re ⟪·, ·⟫_ℂ` form a smooth Riemannian metric, the pairing
of order `s` of a smooth section `v` with a smooth section `u` is `∫ ⟪v, u⟫_ℂ dμ`, for the
Hermitian inner products. -/
theorem sectionChartSobolevPairing_toSectionChartSobolevSpace_eq_integral_inner
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (v u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (s : ℝ) :
    (letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x);
      sectionChartSobolevPairing μ he ψ t ρ hρ b v s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) = ∫ x, ⟪v x, u x⟫_ℂ ∂μ := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ]
  simp only [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_eq_inner]

include hμ hψ hρψ in
/-- **The pairing of order `0` is the `L²` inner product.** For Hermitian fibres whose real parts
`Re ⟪·, ·⟫_ℂ` form a smooth Riemannian metric, pairing an element `x` of `H⁰(M; E)` with a smooth
section `v` is taking the `L²(E, μ)` inner product of `v` with `x`, read through the isomorphism
`H⁰(M; E) ≃ L²(E, μ)` (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`). This is the bundle
form of `TauCeti.chartSobolevPairing_apply_eq_inner_chartSobolevSpaceZeroEquivLp`. -/
theorem sectionChartSobolevPairing_apply_eq_inner_sectionChartSobolevSpaceZeroEquivLpSection
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : sectionChartSobolevSpace he ψ t ρ hρ b 0) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    sectionChartSobolevPairing μ he ψ t ρ hρ b v 0 x =
      ⟪ContMDiffSection.toLp 2 μ v, sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ
        hρψ x⟫_ℂ := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  rw [sectionChartSobolevPairing_eq hμ hψ hρψ (innerSL ℂ (ContMDiffSection.toLp 2 μ v) ∘L
      (sectionChartSobolevSpaceZeroEquivLpSection μ he ψ t ρ hρ b hμ hψ hρψ :
        sectionChartSobolevSpace he ψ t ρ hρ b 0 →L[ℂ] LpSection ℂ V E 2 μ))
      fun u ↦ by simp [ContMDiffSection.inner_toLp, extendRCLike_innerₗ_eq_inner],
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]

omit [SecondCountableTopology M] [ContinuousFiberNorm V E] in
include hμ hψ hρψ in
/-- **Positivity of the pairing.** For Hermitian fibres whose real parts form a smooth Riemannian
metric, a smooth section `v` whose pairing with its own element of `H^s(M; E)` vanishes is zero, as
`μ` is positive on nonempty open sets. -/
theorem eq_zero_of_sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {s : ℝ}
    (h : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      sectionChartSobolevPairing μ he ψ t ρ hρ b v s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s v) = 0) :
    v = 0 := by
  -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
  exact (sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff hμ hψ hρψ).1 h

end TauCeti
