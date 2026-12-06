/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Normed.Operator.Compact.Domination
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Rellich–Kondrachov theorem for sections of a vector bundle

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
manifold `M` without boundary with a smooth Riemannian metric, and let `∇` be a smooth connection
on `V` compatible with the metric, with its Sobolev space `H¹(V)` (`CovariantDerivative.SobolevH1`).
This file proves that the value map `J : H¹(V) → L²(V)` is a compact operator
(`CovariantDerivative.SobolevH1.isCompactOperator_toLp`): a bounded sequence in `H¹(V)` has a
subsequence converging in `L²(V)`. It is the bundle version of the scalar theorem
`TauCeti.Manifold.SobolevH1.isCompactOperator_toLp`, from which it is deduced.

Compactness of `J` is what makes the operators built on `H¹(V)` by Lax–Milgram, such as the rough
Laplacian `∇*∇` of `CovariantDerivative.SobolevH1.roughLaplacian`, have compact resolvent, and so
gives their eigensection expansions.

## The argument

Pairing a section with a fixed smooth section `s` reduces the bundle to functions. For smooth `σ`,
metric compatibility gives `d⟪σ, s⟫ = ⟪∇σ, s⟫ + ⟪σ, ∇s⟫`, so the `H¹` norm of the function
`⟪σ, s⟫` is bounded by a multiple of the `H¹` norm of `σ`; the pointwise estimate is
`CovariantDerivative.IsMetricCompatible.norm_sq_mgradient_inner_le`. Hence
`σ ↦ ⟪σ, s⟫` extends to a continuous linear map `H¹(V) → H¹(M)`, and its composite with the
compact value map `H¹(M) → L²(M)` is compact.

A finite Parseval frame of smooth sections `s_k` (`IsCompact.exists_sum_inner_smul_apply_eq`)
sees the whole fibre: `‖v‖² = ∑ₖ ⟪v, s_k(x)⟫²` for every `v ∈ V_x`. So the `L²` norm of a
section is dominated by the `L²` norms of the functions `⟪σ, s_k⟫`, first for smooth sections and
then on all of `H¹(V)` by density, and an operator dominated by finitely many compact operators is
compact (`IsCompactOperator.of_norm_le_mul_sum`).

## Main results

* `CovariantDerivative.SobolevH1.isCompactOperator_toLp`: **Rellich–Kondrachov**, the value map
  `H¹(V) → L²(V)` is compact.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), Theorem 2.34.
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 (Rellich's lemma for sections of vector bundles).
-/

public section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] {cov : CovariantDerivative I F V}

/-! ### Pairing with a fixed smooth section -/

/-- The fibre inner product `x ↦ ⟪σ x, s x⟫` of two smooth sections, as a smooth function. -/
private def innerSmooth (s σ : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ ⟪σ x, s x⟫_ℝ, σ.contMDiff.inner_bundle s.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem innerSmooth_apply (s σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    innerSmooth s σ x = ⟪σ x, s x⟫_ℝ :=
  (rfl)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F V] [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRellich :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Pairing with a fixed smooth section `s`, from smooth sections to `H¹(M)`. -/
private def innerSmoothL (s : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] TauCeti.Manifold.SobolevH1 I M where
  toFun σ := TauCeti.Manifold.SobolevH1.ofSmooth (innerSmooth s σ)
  map_add' σ τ := by
    rw [← map_add]
    congr 1
    ext x
    simp [innerSmooth_apply, inner_add_left]
  map_smul' c σ := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp [innerSmooth_apply, real_inner_smul_left]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle F V] in
private theorem innerSmoothL_apply (s σ : Cₛ^∞⟮I; F, V⟯) :
    innerSmoothL s σ = TauCeti.Manifold.SobolevH1.ofSmooth (innerSmooth s σ) :=
  (rfl)

omit [SecondCountableTopology M] in
/-- **The `H¹` bound for pairing with a smooth section.** If `|s|² ≤ A` and `|∇s|² ≤ B`
everywhere, then `‖⟪σ, s⟫‖²_{H¹(M)} ≤ (3 A + 2 B) ‖σ‖²_{H¹(V)}` for every smooth section `σ`. -/
private theorem norm_innerSmoothL_sq_le (hcov : cov.IsMetricCompatible)
    {s : Cₛ^∞⟮I; F, V⟯} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ x, ‖s x‖ ^ 2 ≤ A)
    (hB : ∀ x, cov.innerCovariantDerivative s s x ≤ B) (σ : Cₛ^∞⟮I; F, V⟯) :
    ‖innerSmoothL s σ‖ ^ 2 ≤ (3 * A + 2 * B) * ‖ofSmooth cov σ‖ ^ 2 := by
  have hσn : Continuous fun x ↦ ‖σ x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      σ.contMDiff.continuous.inner_bundle σ.contMDiff.continuous
  have hσd : Continuous (cov.innerCovariantDerivative σ σ) :=
    (cov.contMDiff_innerCovariantDerivative σ.contMDiff σ.contMDiff).continuous
  -- The pointwise bounds on the function `⟪σ, s⟫` and its gradient.
  have hval (x : M) : innerSmooth s σ x ^ 2 ≤ A * ‖σ x‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le (σ x) (s x)
    simp only [real_inner_self_eq_norm_sq] at h
    rw [innerSmooth_apply, sq]
    nlinarith [hA x, sq_nonneg ‖σ x‖]
  have hgrad (x : M) : ‖TauCeti.Manifold.mgradient I (innerSmooth s σ) x‖ ^ 2 ≤
      2 * A * cov.innerCovariantDerivative σ σ x + 2 * B * ‖σ x‖ ^ 2 := by
    have h := hcov.norm_sq_mgradient_inner_le ((σ.contMDiff x).mdifferentiableAt (by simp))
      ((s.contMDiff x).mdifferentiableAt (by simp))
    have h₁ := mul_le_mul_of_nonneg_right (hA x) (cov.innerCovariantDerivative_self_nonneg σ x)
    have h₂ := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg ‖σ x‖)
    exact h.trans (by nlinarith)
  -- Integrate them.
  have hint₁ : ∫ x, innerSmooth s σ x ^ 2 ∂riemannianVolume I M ≤
      ∫ x, A * ‖σ x‖ ^ 2 ∂riemannianVolume I M :=
    integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
      (continuous_const.mul hσn).integrable_of_compactSpace (.of_forall hval)
  have hint₂ : ∫ x, ‖TauCeti.Manifold.mgradient I (innerSmooth s σ) x‖ ^ 2 ∂riemannianVolume I M ≤
      ∫ x, (2 * A * cov.innerCovariantDerivative σ σ x + 2 * B * ‖σ x‖ ^ 2)
        ∂riemannianVolume I M :=
    integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
      ((continuous_const.mul hσd).add (continuous_const.mul hσn)).integrable_of_compactSpace
      (.of_forall hgrad)
  rw [integral_const_mul] at hint₁
  rw [integral_add (f := fun x ↦ 2 * A * cov.innerCovariantDerivative σ σ x)
    (g := fun x ↦ 2 * B * ‖σ x‖ ^ 2) (continuous_const.mul hσd).integrable_of_compactSpace
    (continuous_const.mul hσn).integrable_of_compactSpace, integral_const_mul,
    integral_const_mul] at hint₂
  have hI₁ : 0 ≤ ∫ x, ‖σ x‖ ^ 2 ∂riemannianVolume I M := integral_nonneg fun x ↦ sq_nonneg _
  have hI₂ : 0 ≤ ∫ x, cov.innerCovariantDerivative σ σ x ∂riemannianVolume I M :=
    integral_nonneg fun x ↦ cov.innerCovariantDerivative_self_nonneg σ x
  rw [innerSmoothL_apply, TauCeti.Manifold.SobolevH1.norm_ofSmooth_sq, norm_ofSmooth_sq]
  nlinarith

omit [SecondCountableTopology M] in
/-- **Pairing with a smooth section is bounded in `H¹`.** For a metric connection and a fixed
smooth section `s`, the `H¹(M)` norm of `⟪σ, s⟫` is bounded by a multiple of the `H¹(V)` norm of
`σ`. -/
private theorem exists_norm_innerSmoothL_le (hcov : cov.IsMetricCompatible)
    (s : Cₛ^∞⟮I; F, V⟯) :
    ∃ C, ∀ σ : Cₛ^∞⟮I; F, V⟯, ‖innerSmoothL s σ‖ ≤ C * ‖ofSmooth cov σ‖ := by
  have hsn : Continuous fun x ↦ ‖s x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using
      s.contMDiff.continuous.inner_bundle s.contMDiff.continuous
  -- Bounds on the compact manifold for `|s|²` and `|∇s|²`.
  obtain ⟨A₀, hA₀⟩ := (isCompact_range hsn).bddAbove
  obtain ⟨B₀, hB₀⟩ := (isCompact_range
    (cov.contMDiff_innerCovariantDerivative s.contMDiff s.contMDiff).continuous).bddAbove
  have hK : 0 ≤ 3 * max A₀ 0 + 2 * max B₀ 0 := by positivity
  refine ⟨Real.sqrt (3 * max A₀ 0 + 2 * max B₀ 0), fun σ ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hK]
  exact norm_innerSmoothL_sq_le hcov (le_max_right _ _) (le_max_right _ _)
    (fun x ↦ (hA₀ (mem_range_self x)).trans (le_max_left _ _))
    (fun x ↦ (hB₀ (mem_range_self x)).trans (le_max_left _ _)) σ

/-- Pairing with a fixed smooth section `s`, extended to `H¹(V) → H¹(M)`. -/
private def innerL (s : Cₛ^∞⟮I; F, V⟯) : cov.SobolevH1 →L[ℝ] TauCeti.Manifold.SobolevH1 I M :=
  (innerSmoothL s).extendOfNorm (ofSmooth cov)

omit [SecondCountableTopology M] in
private theorem innerL_ofSmooth (hcov : cov.IsMetricCompatible)
    (s σ : Cₛ^∞⟮I; F, V⟯) :
    innerL (cov := cov) s (ofSmooth cov σ) =
      TauCeti.Manifold.SobolevH1.ofSmooth (innerSmooth s σ) :=
  LinearMap.extendOfNorm_eq (denseRange_ofSmooth cov) (exists_norm_innerSmoothL_le hcov s) σ

/-! ### Rellich–Kondrachov -/

/-- **The Rellich–Kondrachov theorem for sections.** For a smooth metric connection `∇` on a
smooth vector bundle `V` with a smooth fibre metric over a compact manifold without boundary with a
smooth Riemannian metric, the value map `H¹(V) → L²(V)` is a compact operator: every bounded
sequence in `H¹(V)` has a subsequence converging in `L²(V)`. -/
theorem isCompactOperator_toLp [I.Boundaryless] [T2Space M] (hcov : cov.IsMetricCompatible) :
    IsCompactOperator (toLp cov) := by
  -- A finite Parseval frame `sₖ`: `v = ∑ₖ ⟪sₖ(y), v⟫ sₖ(y)`, so `‖v‖² = ∑ₖ ⟪v, sₖ(y)⟫²`.
  obtain ⟨N, s, -, hs₀⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (n := ∞)
    (F := F) (V := V)
  let ι := Fin N
  have hs (y : M) (v : V y) : ‖v‖ ^ 2 ≤ ∑ k, ⟪v, s k y⟫_ℝ ^ 2 := by
    have h := congrArg (fun w ↦ ⟪w, v⟫_ℝ) (hs₀ y (mem_univ y) v)
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm, sq]).le
  let K : ι → cov.SobolevH1 →L[ℝ] Lp ℝ 2 (riemannianVolume I M) := fun k ↦
    TauCeti.Manifold.SobolevH1.toLp.comp (innerL (s k))
  have hK (k : ι) : IsCompactOperator (K k) :=
    TauCeti.Manifold.SobolevH1.isCompactOperator_toLp.comp_clm _
  -- The `L²` norm is dominated by the `L²` norms of the pairings, first on smooth sections.
  have hsq (w : cov.SobolevH1) : ‖toLp cov w‖ ^ 2 ≤ ∑ k, ‖K k w‖ ^ 2 := by
    induction w using induction_on with
    | hp =>
      exact isClosed_le ((toLp cov).continuous.norm.pow 2)
        (continuous_finsetSum _ fun k _ ↦ (K k).continuous.norm.pow 2)
    | h σ =>
      have hcont (k : ι) : Continuous fun x ↦ ⟪σ x, s k x⟫_ℝ ^ 2 :=
        (σ.contMDiff.continuous.inner_bundle (s k).contMDiff.continuous).pow 2
      have hK' (k : ι) : ‖K k (ofSmooth cov σ)‖ ^ 2 =
          ∫ x, ⟪σ x, s k x⟫_ℝ ^ 2 ∂riemannianVolume I M := by
        simp only [K, ContinuousLinearMap.comp_apply, innerL_ofSmooth hcov,
          TauCeti.Manifold.SobolevH1.norm_toLp_ofSmooth_sq, innerSmooth_apply]
      have hσ : ‖toLp cov (ofSmooth cov σ)‖ ^ 2 = ∫ x, ‖σ x‖ ^ 2 ∂riemannianVolume I M := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth]
        simp only [real_inner_self_eq_norm_sq]
      simp only [hK', hσ]
      rw [← integral_finsetSum _ fun k _ ↦ (hcont k).integrable_of_compactSpace]
      exact integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
        (continuous_finsetSum _ fun k _ ↦ hcont k).integrable_of_compactSpace
        (.of_forall fun x ↦ hs x (σ x))
  refine IsCompactOperator.of_norm_le_mul_sum (toLp cov).toLinearMap K hK (C := 1) fun w ↦ ?_
  rw [one_mul, ContinuousLinearMap.coe_coe]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ norm_nonneg _) two_ne_zero).1 ((hsq w).trans ?_)
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg _

end CovariantDerivative.SobolevH1
