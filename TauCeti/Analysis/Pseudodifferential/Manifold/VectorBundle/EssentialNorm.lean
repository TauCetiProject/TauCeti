/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Lp
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
import TauCeti.Analysis.Fredholm.EssentialNorm
import TauCeti.Analysis.Normed.Operator.Compact.Compression
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2

/-!
# The principal symbol as the distance to the compact operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector bundles of finite rank with
smooth Hermitian metrics. A classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `0`
extends to a bounded operator `T : L²(E, μ) → L²(F, μ)` (`TauCeti.sectionLpExtension`). This file
shows that the distance in operator norm from `T` to the compact operators is the supremum of the
norms of the principal symbol `σ₀(P)(x, ξ) : E_x → F_x`
(`TauCeti.sectionClassicalPrincipalSymbol`):

`inf {‖T - K‖ : K compact} = sup {‖σ₀(P)(x, ξ)‖ : x ∈ M, ξ ∈ T*ₓM}`

(`TauCeti.infDist_sectionLpExtension_compactOperator_le_iff`), and that the infimum is attained
(`TauCeti.exists_isCompactOperator_norm_sectionLpExtension_sub_le`).

So the principal symbol extends by continuity to the norm closure of the operators of order `0`,
and the kernel of the extended symbol consists of the compact operators: if the extensions of
operators `Rᵢ` of order `0` converge in operator norm to `T`, then `T` is compact exactly when the
principal symbols `σ₀(Rᵢ)` converge uniformly to `0`
(`TauCeti.isCompactOperator_iff_of_tendsto_sectionLpExtension`). For a single operator this is the
criterion that `T` is compact exactly when `σ₀(P) = 0`
(`TauCeti.isCompactOperator_sectionLpExtension_iff`), which needs no smoothness of the metrics.

## The argument

* **The symbol is bounded by the operator norm.** Let `P'` be the formal adjoint of `P`. The
  operator `‖T‖² - P' P` is formally self-adjoint and nonnegative, as `‖T‖² - T† T` is, so its
  principal symbol `‖T‖² - σ₀(P)* σ₀(P)` is positive
  (`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq`).
* **Compact operators do not change the bound.** Let `K` be compact and `ε > 0`. Smooth sections are
  dense, so there is an orthogonal projection `Π` onto the span of finitely many of them with
  `‖K - Π K‖ ≤ ε`. It has a smooth kernel, so `(1 - Π) P` has the principal symbol of `P`, while its
  extension `(1 - Π) T = (1 - Π) (T - K) + (K - Π K)` has norm at most `‖T - K‖ + ε`.
* **The bound is attained.** If `‖σ₀(P)(x, ξ)‖ ≤ c` everywhere, then `t - P' P` is elliptic for
  every `t > c²`, so `t - T† T` is a Fredholm operator on `L²(E, μ)`. By
  `ContinuousLinearMap.exists_isCompactOperator_norm_sub_le_of_forall_isFredholm` some compact
  operator is at distance at most `c` from `T`.

## Main results

* `TauCeti.IsSectionClassicalElliptic.isFredholm_sectionLpExtension`: the extension to `L²` of an
  elliptic operator of order `0` is Fredholm.
* `TauCeti.isCompactOperator_sectionLpExtension_iff`: the extension to `L²` of an operator of order
  `0` is compact exactly when its principal symbol vanishes.
* `TauCeti.norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_sub_mul`:
  `‖σ₀(P)(x, ξ) v‖ ≤ ‖T - K‖ ‖v‖` for compact `K`.
* `TauCeti.exists_isCompactOperator_norm_sectionLpExtension_sub_le`: a bound `c` for the principal
  symbol gives a compact `K` with `‖T - K‖ ≤ c`.
* `TauCeti.infDist_sectionLpExtension_compactOperator_le_iff`: the distance from `T` to the compact
  operators is the supremum of the norms of the principal symbol.
* `TauCeti.isCompactOperator_iff_of_tendsto_sectionLpExtension`: compactness of operator-norm limits
  of operators of order `0`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace Distributions

namespace TauCeti

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- The quadratic form of `t - A` at `v`, where `w = A v`. -/
private theorem re_inner_smul_sub_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℝ) (v w : H) :
    RCLike.re ⟪(t : ℂ) • v - w, v⟫_ℂ = t * ‖v‖ ^ 2 - RCLike.re ⟪w, v⟫_ℂ := by
  rw [inner_sub_left, map_sub, inner_smul_left, Complex.conj_ofReal,
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact congrArg (· - _) (Complex.re_ofReal_mul t _)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- A manifold with a nonzero covector has positive dimension. -/
private theorem neZero_of_covector_ne_zero {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) : NeZero n := by
  refine ⟨?_⟩
  rintro rfl
  exact hξ (ContinuousLinearMap.ext fun w ↦ by
    rw [Subsingleton.elim (α := CoordinateSpace 0) w 0]; exact map_zero ξ)

/-- `sectionLpExtension_toLp` for operators of order `0` on `L²`. -/
private theorem sectionLpExtension_two_toLp (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionLpExtension 2 μ P (ContMDiffSection.toLp 2 μ u) = ContMDiffSection.toLp 2 μ (P u) :=
  sectionLpExtension_toLp hμ hP le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top u

/-- Under the identifications `H⁰ = L²`, the extension of an operator of order `0` to `L²` is its
extension `H⁰(M; E) → H⁰(M; F)`, so the criteria for the latter to be Fredholm or compact apply. -/
private theorem isFredholm_and_isCompactOperator_sectionLpExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    (IsSectionClassicalElliptic 0 P → (sectionLpExtension 2 μ P).IsFredholm) ∧
      (IsCompactOperator (sectionLpExtension 2 μ P) ↔
        ∀ x ξ, sectionClassicalPrincipalSymbol 0 P x ξ = 0) := by
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  let Φ := sectionChartSobolevSpaceZeroEquivLpSection μ
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ (fun i ↦ trivializationAt V E (c i)) ρ hρ
    (Module.finBasis ℂ V) hμ hψ hρψ
  let Φ' := sectionChartSobolevSpaceZeroEquivLpSection μ
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c' i)) φ (fun i ↦ trivializationAt W F (c' i)) χ hχ
    (Module.finBasis ℂ W) hμ hφ hχφ
  let L := sectionChartSobolevExtension (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ
    (fun i ↦ trivializationAt V E (c i)) ρ hρ (Module.finBasis ℂ V)
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (c' i)) φ (fun i ↦ trivializationAt W F (c' i)) χ hχ
    (Module.finBasis ℂ W) P 0 0
  have h : sectionLpExtension 2 μ P =
      (Φ' : _ →L[ℂ] LpSection ℂ W F 2 μ) ∘L L ∘L (Φ.symm : LpSection ℂ V E 2 μ →L[ℂ] _) := by
    refine (eq_sectionLpExtension hμ hP le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top _
      fun u ↦ ?_).symm
    simp [L, Φ, Φ', sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ
      (sub_zero (0 : ℝ)).ge]
  refine ⟨fun hPe ↦ ?_, ?_⟩
  · have hL := hPe.isFredholm_sectionChartSobolevExtension hP (b := Module.finBasis ℂ V)
      (b' := Module.finBasis ℂ W) (hρ := hρ) (hχ := hχ) hψ hρψ hφ hχφ 0
    rw [sub_zero] at hL
    rw [h]
    exact (hL.comp_equiv Φ.symm).equiv_comp Φ'
  · have hL := isCompactOperator_sectionChartSobolevExtension_iff (b := Module.finBasis ℂ V)
      (b' := Module.finBasis ℂ W) (hρ := hρ) (hχ := hχ) hP hψ hρψ hφ hχφ 0
    rw [sub_zero] at hL
    rw [← hL, h]
    refine ⟨fun hK ↦ ?_, fun hK ↦ (hK.comp_clm _).clm_comp _⟩
    convert (hK.comp_clm Φ.toContinuousLinearMap).clm_comp Φ'.symm.toContinuousLinearMap using 1
    ext1 f
    simp [L]

/-- **Elliptic operators of order `0` are Fredholm on `L²`.** On a compact manifold, the extension
`L²(E, μ) → L²(F, μ)` of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `0` is a Fredholm operator. -/
theorem IsSectionClassicalElliptic.isFredholm_sectionLpExtension
    (hPe : IsSectionClassicalElliptic 0 P) (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    (sectionLpExtension 2 μ P).IsFredholm :=
  (isFredholm_and_isCompactOperator_sectionLpExtension hμ hP).1 hPe

/-- **Compactness on `L²` and the principal symbol.** On a compact manifold, the extension
`L²(E, μ) → L²(F, μ)` of a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `0` is
compact if and only if the principal symbol `σ₀(P)` vanishes. -/
theorem isCompactOperator_sectionLpExtension_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) :
    IsCompactOperator (sectionLpExtension 2 μ P) ↔
      ∀ x ξ, sectionClassicalPrincipalSymbol 0 P x ξ = 0 :=
  (isFredholm_and_isCompactOperator_sectionLpExtension hμ hP).2

/-- The operator `t - P' P`, for a formal adjoint `P'` of `P`, extends to `t - T† T`, where `T` is
the extension of `P`, and its principal symbol has the quadratic form
`t ‖v‖² - ‖σ₀(P)(x, ξ) v‖²`. -/
private theorem exists_sectionLpExtension_eq_smul_sub_adjoint_comp [NeZero n]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) (t : ℝ) :
    ∃ A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      A ∈ sectionClassicalPseudodifferentialOperators 0 ∧
      sectionLpExtension 2 μ A = (t : ℂ) • (1 : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ V E 2 μ) -
        ContinuousLinearMap.adjoint (sectionLpExtension 2 μ P) ∘L sectionLpExtension 2 μ P ∧
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 → ∀ v,
        RCLike.re ⟪sectionClassicalPrincipalSymbol 0 A x ξ v, v⟫_ℂ =
          t * ‖v‖ ^ 2 - ‖sectionClassicalPrincipalSymbol 0 P x ξ v‖ ^ 2 := by
  obtain ⟨P', hP', hPP'⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hE hF hP
  have hcomp : P' ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators 0 := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators hP' hP
  have hid : ((t : ℂ) • LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators 0 :=
    Submodule.smul_mem _ _ id_mem_sectionClassicalPseudodifferentialOperators
  -- The adjoint of the extension of `P` is the extension of `P'`.
  have hadj : ContinuousLinearMap.adjoint (sectionLpExtension 2 μ P) = sectionLpExtension 2 μ P' :=
    eq_sectionLpExtension hμ hP' le_rfl ENNReal.one_lt_two ENNReal.ofNat_ne_top _ fun v ↦
      (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (E := E) 2 μ
        ENNReal.ofNat_ne_top).eq_of_inner_right ℂ fun u ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right, sectionLpExtension_two_toLp hμ hP,
          ContMDiffSection.inner_toLp, ContMDiffSection.inner_toLp, hPP']
  refine ⟨(t : ℂ) • LinearMap.id - P' ∘ₗ P, sub_mem hid hcomp, ?_, fun x ξ hξ v ↦ ?_⟩
  · refine (eq_sectionLpExtension hμ (sub_mem hid hcomp) le_rfl ENNReal.one_lt_two
      ENNReal.ofNat_ne_top _ fun u ↦ ?_).symm
    simp [hadj, sectionLpExtension_two_toLp hμ hP, sectionLpExtension_two_toLp hμ hP']
  · have hσ := sectionClassicalPrincipalSymbol_comp hP' hP x ξ
    rw [add_zero] at hσ
    rw [sectionClassicalPrincipalSymbol_sub hid hcomp, hσ, sectionClassicalPrincipalSymbol_smul
      id_mem_sectionClassicalPseudodifferentialOperators, sectionClassicalPrincipalSymbol_id x hξ]
    have h := inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq hμ hE hF hP hPP'
      x ξ v (sectionClassicalPrincipalSymbol 0 P x ξ v)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
      re_inner_smul_sub_self, inner_re_symm, ← h, inner_self_eq_norm_sq]

/-- The principal symbol is bounded by the operator norm of the extension to `L²`. This is the case
`K = 0` of
`TauCeti.norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_sub_mul`. -/
private theorem norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_mul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) :
    ‖sectionClassicalPrincipalSymbol 0 P x ξ v‖ ≤ ‖sectionLpExtension 2 μ P‖ * ‖v‖ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [sectionClassicalPrincipalSymbol_zero_covector]
    simpa using by positivity
  have := neZero_of_covector_ne_zero hξ
  set T := sectionLpExtension 2 μ P
  obtain ⟨A, hA, hAT, hσ⟩ :=
    exists_sectionLpExtension_eq_smul_sub_adjoint_comp hμ hE hF hP (‖T‖ ^ 2)
  -- The operator `‖T‖² - P' P` is formally self-adjoint and nonnegative, since `‖T‖² - T† T` is.
  have hpos := isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq (P := A)
    (m := 0) hμ hE (fun u w ↦ ?_) (fun u ↦ ?_) x ξ
  · have h := hpos.re_inner_nonneg_left v
    rw [hσ x ξ hξ v, sub_nonneg, ← mul_pow] at h
    exact le_of_sq_le_sq h (by positivity)
  · rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp,
      ← sectionLpExtension_two_toLp hμ hA, ← sectionLpExtension_two_toLp hμ hA, hAT]
    simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, T,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · rw [← ContMDiffSection.inner_toLp, ← sectionLpExtension_two_toLp hμ hA, hAT]
    set f := ContMDiffSection.toLp 2 μ u
    have h : ‖T f‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm f) 2
    change 0 ≤ RCLike.re ⟪((‖T‖ ^ 2 : ℝ) : ℂ) • f - ContinuousLinearMap.adjoint T (T f), f⟫_ℂ
    rw [re_inner_smul_sub_self, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq]
    exact sub_nonneg.2 h

/-- **The principal symbol is bounded by the distance to the compact operators.** Let `P` be a
classical pseudodifferential operator of order `0` between bundles with smooth Hermitian metrics
over a compact manifold, `T : L²(E, μ) → L²(F, μ)` its extension, and `K` a compact operator. Then
`‖σ₀(P)(x, ξ) v‖ ≤ ‖T - K‖ ‖v‖` for every covector `ξ ∈ T*ₓM` and `v ∈ E_x`. -/
theorem norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_sub_mul
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0)
    {K : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ} (hK : IsCompactOperator K) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) :
    ‖sectionClassicalPrincipalSymbol 0 P x ξ v‖ ≤ ‖sectionLpExtension 2 μ P - K‖ * ‖v‖ := by
  set T := sectionLpExtension 2 μ P
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [← div_le_iff₀ (norm_pos_iff.2 hv)]
  refine le_of_forall_pos_le_add fun ε hε ↦ (div_le_iff₀ (norm_pos_iff.2 hv)).2 ?_
  -- A finite-rank orthogonal projection `Π` onto smooth sections with `‖K - Π K‖ ≤ ε`.
  obtain ⟨s, hsD, hs⟩ := hK.exists_finset_subset_norm_sub_starProjection_span_comp_le
    (ContMDiffSection.denseRange_toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (E := F) 2 μ
      ENNReal.ofNat_ne_top) hε
  set U := Submodule.span ℂ (s : Set (LpSection ℂ W F 2 μ))
  have hU : U ≤ LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := W)
    (E := F) 2 μ) := Submodule.span_le.2 hsD
  obtain ⟨Q, hQ, hQU⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection hμ hF U hU
  have hQ' (m : ℝ) :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m hQ
  have hQP (m : ℝ) : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators (hQ' m) hP
  -- `P - Q P` has the principal symbol of `P` and extends to `(1 - Π) T`.
  have hext : sectionLpExtension 2 μ (P - Q ∘ₗ P) = Uᗮ.starProjection ∘L T := by
    refine (eq_sectionLpExtension hμ (sub_mem hP (hQP 0)) le_rfl ENNReal.one_lt_two
      ENNReal.ofNat_ne_top _ fun u ↦ ?_).symm
    simp [T, sectionLpExtension_two_toLp hμ hP, hQU, Submodule.starProjection_orthogonal]
  have hσ := norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_mul hμ hE hF
    (sub_mem hP (hQP 0)) x ξ v
  rw [sectionClassicalPrincipalSymbol_sub hP (hQP 0),
    sectionClassicalPrincipalSymbol_eq_zero_of_mem_sub_one (hQP _), sub_zero, hext] at hσ
  refine hσ.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  have h : Uᗮ.starProjection ∘L T =
      Uᗮ.starProjection ∘L (T - K) + (K - U.starProjection ∘L K) := by
    ext1 f; simp [Submodule.starProjection_orthogonal]
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ hs)
  simpa using (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le Uᗮ) (norm_nonneg (T - K)))

/-- **A bound for the principal symbol is attained as a distance to a compact operator.** Let `P` be
a classical pseudodifferential operator of order `0` between bundles with smooth Hermitian metrics
over a compact manifold, and `T : L²(E, μ) → L²(F, μ)` its extension. If
`‖σ₀(P)(x, ξ) v‖ ≤ c ‖v‖` for every covector `ξ ∈ T*ₓM` and `v ∈ E_x`, there is a compact operator
`K` with `‖T - K‖ ≤ c`. -/
theorem exists_isCompactOperator_norm_sectionLpExtension_sub_le
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x),
      ‖sectionClassicalPrincipalSymbol 0 P x ξ v‖ ≤ c * ‖v‖) :
    ∃ K : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ,
      IsCompactOperator K ∧ ‖sectionLpExtension 2 μ P - K‖ ≤ c := by
  obtain rfl | hn := eq_or_ne n 0
  · -- Over a manifold of dimension `0` every covector vanishes, so the extension is compact.
    refine ⟨_, (isCompactOperator_sectionLpExtension_iff hμ hP).2 fun x ξ ↦ ?_,
      by simpa using hc⟩
    have hξ : ξ = 0 := by_contra fun hξ ↦ (neZero_of_covector_ne_zero hξ).out rfl
    rw [hξ, sectionClassicalPrincipalSymbol_zero_covector]
  have : NeZero n := ⟨hn⟩
  refine ContinuousLinearMap.exists_isCompactOperator_norm_sub_le_of_forall_isFredholm _ hc
    fun t ht ↦ ?_
  obtain ⟨A, hA, hAT, hσ⟩ := exists_sectionLpExtension_eq_smul_sub_adjoint_comp hμ hE hF hP t
  rw [← hAT]
  refine IsSectionClassicalElliptic.isFredholm_sectionLpExtension (isSectionClassicalElliptic_iff.2
    fun x ↦ isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_) hμ hA
  have := VectorBundle.finiteDimensional ℂ V E x
  -- The quadratic form of the symbol is at least `(t - c²) ‖v‖²`, so the symbol is injective.
  have hinj : Function.Injective (sectionClassicalPrincipalSymbol 0 A x ξ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    have h1 := hσ x ξ hξ v
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h x ξ v) 2
    rw [hv, inner_zero_left, map_zero] at h1
    rw [mul_pow] at h2
    have h3 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    simpa using h3
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **The distance to the compact operators is the norm of the principal symbol.** Let `P` be a
classical pseudodifferential operator of order `0` between bundles with smooth Hermitian metrics
over a compact manifold, and `T : L²(E, μ) → L²(F, μ)` its extension. The distance in operator norm
from `T` to the compact operators is the supremum of the norms of the principal symbols
`σ₀(P)(x, ξ)`: it is at most `c ≥ 0` if and only if `‖σ₀(P)(x, ξ) v‖ ≤ c ‖v‖` for every covector
`ξ ∈ T*ₓM` and `v ∈ E_x`. -/
theorem infDist_sectionLpExtension_compactOperator_le_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 0) {c : ℝ} (hc : 0 ≤ c) :
    Metric.infDist (sectionLpExtension 2 μ P)
        (compactOperator (RingHom.id ℂ) (LpSection ℂ V E 2 μ) (LpSection ℂ W F 2 μ)) ≤ c ↔
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x),
        ‖sectionClassicalPrincipalSymbol 0 P x ξ v‖ ≤ c * ‖v‖ := by
  refine ⟨fun h x ξ v ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    rw [← div_le_iff₀ (norm_pos_iff.2 hv)]
    refine ((Metric.le_infDist ⟨0, zero_mem _⟩).2 fun K hK ↦ ?_).trans h
    rw [dist_eq_norm, div_le_iff₀ (norm_pos_iff.2 hv)]
    exact norm_sectionClassicalPrincipalSymbol_apply_le_norm_sectionLpExtension_sub_mul hμ hE hF hP
      hK x ξ v
  · obtain ⟨K, hK, hKc⟩ := exists_isCompactOperator_norm_sectionLpExtension_sub_le hμ hE hF hP hc h
    exact (Metric.infDist_le_dist_of_mem hK).trans (by rwa [dist_eq_norm])

/-- **Compact limits of operators of order `0`.** Let `Rᵢ` be classical pseudodifferential operators
of order `0` between bundles with smooth Hermitian metrics over a compact manifold, whose extensions
to `L²` converge in operator norm to `T : L²(E, μ) → L²(F, μ)`. Then `T` is compact if and only if
the principal symbols `σ₀(Rᵢ)` converge to `0` uniformly in the covector. -/
theorem isCompactOperator_iff_of_tendsto_sectionLpExtension {ι : Type*} {l : Filter ι} [l.NeBot]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {R : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hR : ∀ i, R i ∈ sectionClassicalPseudodifferentialOperators 0)
    {T : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ}
    (hT : Filter.Tendsto (fun i ↦ sectionLpExtension 2 μ (R i)) l (nhds T)) :
    IsCompactOperator T ↔ ∀ ε > 0, ∀ᶠ i in l,
      ∀ x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x),
        ‖sectionClassicalPrincipalSymbol 0 (R i) x ξ v‖ ≤ ε * ‖v‖ := by
  set C := compactOperator (RingHom.id ℂ) (LpSection ℂ V E 2 μ) (LpSection ℂ W F 2 μ)
  have hlim := ((Metric.continuous_infDist_pt (C : Set _)).tendsto T).comp hT
  have hC : IsCompactOperator T ↔ Metric.infDist T (C : Set _) = 0 :=
    (isClosed_setOfPred_isCompactOperator.mem_iff_infDist_zero ⟨0, zero_mem C⟩ :)
  rw [hC]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hlim.eventually (gt_mem_nhds (h.trans_lt hε))] with i hi
    exact (infDist_sectionLpExtension_compactOperator_le_iff hμ hE hF (hR i) hε.le).1 hi.le
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
    refine le_of_tendsto hlim ((h ε hε).mono fun i hi ↦ ?_)
    simpa using
      (infDist_sectionLpExtension_compactOperator_le_iff hμ hE hF (hR i) hε.le).2 hi

end TauCeti
