/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.NormallyHyperbolic.Basic
public import TauCeti.Geometry.Manifold.Lorentzian.Null.Minkowski
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorField.Constant

/-!
# Checks for normally hyperbolic operators on Minkowski space

Let `E` be a finite-dimensional real inner product space with orthonormal basis `b`, and let `∇` be
a connection on a vector bundle over `ℝ × E`. The connection wave operator of squared speed `c` is
`∂ₜ² - c Δ` with every derivative replaced by a covariant one,

`P_c = ∇_t ∇_t - c ∑ᵢ ∇_{bᵢ} ∇_{bᵢ}` (`waveOperator`),

with principal symbol `σ(P_c)(τ, ξ) = (τ² - c |ξ|²) Id`.

* `P_1`, that is `□ = ∂ₜ² - Δ`, is normally hyperbolic for the Minkowski metric `-dt² + |dx|²`. Over
  a nonzero fibre, its characteristic covectors are those with `τ² = |ξ|²`.
* Over a bundle of nonzero rank, the light cones `{t - |x| = a, x ≠ 0}` are characteristic for `□`.
  Over any bundle, `dt` is not a characteristic covector, so the hyperplanes `{t = a}` are nowhere
  characteristic.
* **Negative control.** Let `c ≠ 1`, for instance `c = 2`. If `E ≠ 0` and the bundle has a
  nonzero fibre, then the operator `P_c` is not normally hyperbolic for the Minkowski metric. For
  `c ≠ 0` it is so for `-dt² + c⁻¹ |dx|²` (`speedMetric`), so the metric has to match the speed.
-/

public section

noncomputable section

open Bundle Function
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.NormallyHyperbolicExample

open CovariantDerivative TauCeti.Manifold ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-! ### The metric `-dt² + c⁻¹ |dx|²` -/

variable (E) in
/-- The bilinear form `((t, x), (s, y)) ↦ -ts + c⁻¹ ⟪x, y⟫` on `ℝ × E`. -/
def speedForm (c : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ :=
  -(ContinuousLinearMap.mul ℝ ℝ).bilinearComp (.fst ℝ ℝ E) (.fst ℝ ℝ E) +
    c⁻¹ • ContinuousLinearMap.bilinearComp (σ₁₃ := .id ℝ) (innerSL ℝ) (.snd ℝ ℝ E) (.snd ℝ ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The form `speedForm E c` pairs `(t, x)` and `(s, y)` to `-ts + c⁻¹ ⟪x, y⟫`. -/
theorem speedForm_apply (c : ℝ) (v w : ℝ × E) :
    speedForm E c v w = -(v.1 * w.1) + c⁻¹ * ⟪v.2, w.2⟫_ℝ := by
  simp [speedForm, innerSL_apply_apply ℝ]

omit [FiniteDimensional ℝ E] in
/-- The form `speedForm E c` is symmetric. -/
theorem isSymm_speedForm (c : ℝ) : (speedForm E c).toBilinForm.IsSymm :=
  ⟨fun v w ↦ by simp [speedForm_apply, mul_comm v.1, real_inner_comm v.2]⟩

omit [FiniteDimensional ℝ E] in
/-- The form `speedForm E c` is nondegenerate for `c ≠ 0`. -/
theorem nondegenerate_speedForm {c : ℝ} (hc : c ≠ 0) :
    (speedForm E c).toBilinForm.Nondegenerate := by
  have key (v : ℝ × E) (h : ∀ w, speedForm E c v w = 0) : v = 0 :=
    Prod.ext (by simpa [speedForm_apply] using h (1, 0))
      (by simpa [speedForm_apply, hc] using h (0, v.2))
  exact ⟨fun v hv ↦ key v hv, fun v hv ↦ key v fun w ↦ ((isSymm_speedForm c).eq v w).trans (hv w)⟩

variable (E) in
/-- The metric `-dt² + c⁻¹ |dx|²` on `ℝ × E`, for `c ≠ 0`. For `c = 1` it is the Minkowski metric,
and for `c > 0` its null vectors are those of speed `c^(1/2)`. -/
def speedMetric {c : ℝ} (hc : c ≠ 0) (k : ℕ∞ω := ∞) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × E)) (M := ℝ × E) k :=
  .const (speedForm E c) (isSymm_speedForm c) (nondegenerate_speedForm hc)

omit [FiniteDimensional ℝ E] in
/-- The metric `-dt² + c⁻¹ |dx|²` pairs `(t, x)` and `(s, y)` to `-ts + c⁻¹ ⟪x, y⟫`. -/
theorem speedMetric_apply {c : ℝ} (hc : c ≠ 0) {k : ℕ∞ω} (p v w : ℝ × E) :
    speedMetric E hc k p v w = -(v.1 * w.1) + c⁻¹ * ⟪v.2, w.2⟫_ℝ :=
  (ContMDiffNondegenerateMetric.const_apply _ _ _ p v w).trans (speedForm_apply c v w)

/-- For `c = 1` the metric `-dt² + c⁻¹ |dx|²` is the Minkowski metric. -/
theorem speedMetric_one (k : ℕ∞ω) :
    speedMetric E one_ne_zero k = (minkowskiMetric E k).val :=
  ContMDiffNondegenerateMetric.ext fun p v w ↦ by
    rw [LorentzianMetric.val_apply]
    exact (speedMetric_apply one_ne_zero p v w).trans <| by
      rw [inv_one, one_mul]
      exact (minkowskiMetric_apply_eq_inner p v w).symm

omit [FiniteDimensional ℝ E] in
/-- A covector `φ` on `ℝ × E` is represented, for the form `speedForm E c`, by the vector
`(-φ(1, 0), c ∑ᵢ φ(0, bᵢ) bᵢ)`. -/
private theorem speedForm_apply_sharp {c : ℝ} (hc : c ≠ 0) (φ : ℝ × E →L[ℝ] ℝ) (w : ℝ × E) :
    speedForm E c (-φ (1, 0), c • ∑ i, φ (0, b i) • b i) w = φ w := by
  have hw : w = w.1 • ((1, 0) : ℝ × E) + ∑ i, ⟪b i, w.2⟫_ℝ • ((0, b i) : ℝ × E) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, b.sum_repr' w.2]
  conv_rhs => rw [hw]
  rw [speedForm_apply]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, real_inner_smul_left, sum_inner]
  rw [inv_mul_cancel_left₀ hc]
  simp only [mul_comm, mul_neg, neg_neg]

/-- The inverse of the metric `-dt² + c⁻¹ |dx|²` is `g⁻¹(ξ, ξ) = -ξ(∂ₜ)² + c ∑ᵢ ξ(bᵢ)²`. -/
theorem dualForm_speedMetric_apply_self {k : ℕ∞ω} {c : ℝ} (hc : c ≠ 0) (p : ℝ × E)
    (ξ : TangentSpace 𝓘(ℝ, ℝ × E) p →L[ℝ] ℝ) :
    (speedMetric E hc k p).toBilinForm.dualForm ((speedMetric E hc k).nondegenerate p) ξ ξ =
      -ξ ((1, 0) : ℝ × E) ^ 2 + c * ∑ i, ξ ((0, b i) : ℝ × E) ^ 2 := by
  -- Read the covector `ξ` on `TangentSpace 𝓘(ℝ, ℝ × E) p = ℝ × E` as a functional on `ℝ × E`.
  let φ : ℝ × E →L[ℝ] ℝ := ξ
  have hsharp : ((-φ (1, 0), c • ∑ i, φ (0, b i) • b i) : ℝ × E) =
      (speedMetric E hc k).sharp p (ξ : TangentSpace 𝓘(ℝ, ℝ × E) p →ₗ[ℝ] ℝ) :=
    ((speedMetric E hc k).eq_sharp_iff p _ _).2 fun w ↦
      (ContMDiffNondegenerateMetric.const_apply _ _ _ p _ w).trans (speedForm_apply_sharp b hc φ w)
  rw [LinearMap.BilinForm.dualForm_apply_eq, ← flat_eq_toDual, flat_symm, ← hsharp]
  have hv : ((-φ (1, 0), c • ∑ i, φ (0, b i) • b i) : ℝ × E) =
      -φ (1, 0) • ((1, 0) : ℝ × E) + c • ∑ i, φ (0, b i) • ((0, b i) : ℝ × E) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  have key : φ (-φ (1, 0), c • ∑ i, φ (0, b i) • b i) =
      -φ (1, 0) ^ 2 + c * ∑ i, φ (0, b i) ^ 2 := by
    rw [hv]
    simp only [map_add, map_smul, map_sum, smul_eq_mul, pow_two, neg_mul]
  exact key

/-! ### The connection wave operator of squared speed `c` -/

variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  {V : ℝ × E → Type*} [TopologicalSpace (TotalSpace F₀ V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F₀ V] [VectorBundle ℝ F₀ V]
  (cov : CovariantDerivative 𝓘(ℝ, ℝ × E) F₀ V) [ContMDiffCovariantDerivative cov ∞]

/-- The operator `∇_w ∇_w` for a constant vector field `w` on `ℝ × E`. -/
def secondDeriv (w : ℝ × E) :
    differentialOperators ℝ C^∞⟮𝓘(ℝ, ℝ × E), ℝ × E; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, ℝ × E); F₀, V⟯
      Cₛ^∞⟮𝓘(ℝ, ℝ × E); F₀, V⟯ 2 :=
  ⟨cov.alongVectorField (constVectorFieldSection ∞ w) ∘ₗ
      cov.alongVectorField (constVectorFieldSection ∞ w),
    comp_mem_differentialOperators (cov.alongVectorField_mem_differentialOperators_one _)
      (cov.alongVectorField_mem_differentialOperators_one _)⟩

/-- The connection wave operator `P_c = ∇_t ∇_t - c ∑ᵢ ∇_{bᵢ} ∇_{bᵢ}` of squared speed `c`. For the
flat connection on functions it is `∂ₜ² - c Δ`. -/
def waveOperator (c : ℝ) :
    differentialOperators ℝ C^∞⟮𝓘(ℝ, ℝ × E), ℝ × E; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, ℝ × E); F₀, V⟯
      Cₛ^∞⟮𝓘(ℝ, ℝ × E); F₀, V⟯ 2 :=
  secondDeriv cov (1, 0) - c • ∑ i, secondDeriv cov (0, b i)

variable [FiniteDimensional ℝ F₀] [ContMDiffVectorBundle ∞ F₀ V 𝓘(ℝ, ℝ × E)]
  {p : ℝ × E} (hp : 𝓘(ℝ, ℝ × E).IsInteriorPoint p) (ξ : TangentSpace 𝓘(ℝ, ℝ × E) p →L[ℝ] ℝ)

/-- The principal symbol of `∇_w ∇_w` is `ξ(w)² Id`. -/
theorem sectionPrincipalSymbol_secondDeriv (w : ℝ × E) :
    sectionPrincipalSymbol 𝓘(ℝ, ℝ × E) hp (secondDeriv cov w) ξ =
      (ξ w) ^ 2 • LinearMap.id := by
  have h := cov.alongVectorField_mem_differentialOperators_one (constVectorFieldSection ∞ w)
  refine (sectionPrincipalSymbol_comp hp ⟨_, h⟩ ⟨_, h⟩ ξ).trans ?_
  rw [CovariantDerivative.sectionPrincipalSymbol_alongVectorField, constVectorFieldSection_apply,
    LinearMap.smul_comp, LinearMap.id_comp, smul_smul, pow_two]
  -- The constant field has the value `w`, read in `TangentSpace 𝓘(ℝ, ℝ × E) p = ℝ × E`.
  rfl

/-- **The symbol of `∂ₜ² - c Δ`** is `(τ² - c |ξ|²) Id`. -/
theorem sectionPrincipalSymbol_waveOperator (c : ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, ℝ × E) hp (waveOperator b cov c) ξ =
      (ξ ((1, 0) : ℝ × E) ^ 2 - c * ∑ i, ξ ((0, b i) : ℝ × E) ^ 2) • LinearMap.id := by
  have hsum : sectionPrincipalSymbol 𝓘(ℝ, ℝ × E) hp (∑ i, secondDeriv cov (0, b i)) ξ =
      ∑ i, sectionPrincipalSymbol 𝓘(ℝ, ℝ × E) hp (secondDeriv cov (0, b i)) ξ := by
    simp only [sectionPrincipalSymbol_def, map_sum, sum_apply, Finset.smul_sum]
  rw [waveOperator, sectionPrincipalSymbol_sub, sectionPrincipalSymbol_smul, hsum]
  simp only [sectionPrincipalSymbol_secondDeriv, ← Finset.sum_smul, smul_smul, ← sub_smul]

/-- `∂ₜ² - c Δ` is normally hyperbolic for `-dt² + c⁻¹ |dx|²`, for instance `∂ₜ² - 2 Δ` for
`-dt² + ½ |dx|²`. -/
theorem isNormallyHyperbolic_speedMetric_waveOperator {c : ℝ} (hc : c ≠ 0) {k : ℕ∞ω} :
    (speedMetric E hc k).IsNormallyHyperbolic (waveOperator b cov c) :=
  isNormallyHyperbolic_iff.2 fun p hp ξ ↦ by
    rw [sectionPrincipalSymbol_waveOperator, dualForm_speedMetric_apply_self b hc]
    congr 1
    ring

/-- **`□ = ∂ₜ² - Δ` is normally hyperbolic for the Minkowski metric.** -/
theorem isNormallyHyperbolic_minkowskiMetric_waveOperator_one {k : ℕ∞ω} :
    (minkowskiMetric E k).val.IsNormallyHyperbolic (waveOperator b cov 1) :=
  speedMetric_one (E := E) k ▸ isNormallyHyperbolic_speedMetric_waveOperator b cov one_ne_zero

/-- **Negative control.** For `E ≠ 0` and `c ≠ 1` the operator `∂ₜ² - c Δ`, for instance
`∂ₜ² - 2 Δ`, is not normally hyperbolic for the Minkowski metric: at `ξ = ⟪bᵢ, dx⟫` its symbol is
`-c`, and not `-g⁻¹(ξ, ξ) = -1`. The base point `q` only serves to have a nonzero fibre. -/
theorem not_isNormallyHyperbolic_minkowskiMetric_waveOperator [Nontrivial E] (q : ℝ × E)
    [Nontrivial (V q)] {c : ℝ} (hc : c ≠ 1) {k : ℕ∞ω} :
    ¬ (minkowskiMetric E k).val.IsNormallyHyperbolic (waveOperator b cov c) := fun h ↦ by
  obtain ⟨i⟩ : Nonempty ι := b.toBasis.index_nonempty
  obtain ⟨v, hv⟩ := exists_ne (0 : V q)
  let φ : ℝ × E →L[ℝ] ℝ := (innerSL ℝ (b i)).comp (.snd ℝ ℝ E)
  have hφ0 : φ (1, 0) = 0 := by simp [φ]
  have hφ : ∑ j, φ (0, b j) ^ 2 = 1 := by
    classical simp [φ, b.inner_eq_ite]
  have h1 (ξ : TangentSpace 𝓘(ℝ, ℝ × E) q →L[ℝ] ℝ) :
      ξ ((1, 0) : ℝ × E) ^ 2 - c * ∑ j, ξ ((0, b j) : ℝ × E) ^ 2 =
        ξ ((1, 0) : ℝ × E) ^ 2 - 1 * ∑ j, ξ ((0, b j) : ℝ × E) ^ 2 := by
    have h2 := h.sectionPrincipalSymbol_eq BoundarylessManifold.isInteriorPoint ξ
    rw [← (isNormallyHyperbolic_minkowskiMetric_waveOperator_one b cov).sectionPrincipalSymbol_eq
        BoundarylessManifold.isInteriorPoint ξ,
      sectionPrincipalSymbol_waveOperator, sectionPrincipalSymbol_waveOperator] at h2
    exact smul_left_injective ℝ hv (congrArg (· v) h2)
  -- The values of `φ` on `TangentSpace 𝓘(ℝ, ℝ × E) q = ℝ × E` are its values on `ℝ × E`.
  have h2 : φ (1, 0) ^ 2 - c * ∑ j, φ (0, b j) ^ 2 = φ (1, 0) ^ 2 - 1 * ∑ j, φ (0, b j) ^ 2 := h1 φ
  rw [hφ0, hφ] at h2
  exact hc (by linarith)

/-! ### Characteristic covectors and hypersurfaces of `□` -/

/-- Over a nonzero fibre, the characteristic covectors of `□` are those with `τ² = |ξ|²`. -/
theorem not_bijective_sectionPrincipalSymbol_waveOperator_one_iff [Nontrivial (V p)] :
    ¬ Bijective (sectionPrincipalSymbol 𝓘(ℝ, ℝ × E) hp (waveOperator b cov 1) ξ) ↔
      ξ ((1, 0) : ℝ × E) ^ 2 = ∑ i, ξ ((0, b i) : ℝ × E) ^ 2 := by
  rw [(isNormallyHyperbolic_speedMetric_waveOperator b cov
      (one_ne_zero (α := ℝ)) (k := ∞)).bijective_iff_dualForm_ne_zero, not_not,
    dualForm_speedMetric_apply_self b one_ne_zero, one_mul, neg_add_eq_zero]

/-- The hyperplanes `{t = a}` are nowhere characteristic for `□`: its symbol at `dt` is invertible,
since `g⁻¹(dt, dt) = -1`. -/
theorem bijective_sectionPrincipalSymbol_waveOperator_one_mvfderiv_fst :
    Bijective (sectionPrincipalSymbol 𝓘(ℝ, ℝ × E) hp (waveOperator b cov 1)
      (mvfderiv 𝓘(ℝ, ℝ × E) Prod.fst p)) := by
  rw [(isNormallyHyperbolic_minkowskiMetric_waveOperator_one b cov
      (k := ∞)).sectionPrincipalSymbol_mvfderiv_eq,
    minkowskiMetric_apply_gradient_fst, neg_neg, one_smul]
  exact bijective_id

/-- **The light cones `{t - |x| = a, x ≠ 0}` are characteristic for `□`**, on a bundle of
nonzero rank. -/
theorem isCharacteristicHypersurface_lightCone [Nontrivial F₀] {n : ℕ}
    (hn : n + 1 = Module.finrank ℝ (ℝ × E)) (a : ℝ) :
    letI := (isOpticalFunctionOn_fst_sub_norm (E := E) (k := ∞)).levelChartedSpace hn a
    IsCharacteristicHypersurface 𝓘(ℝ, Fin n → ℝ) (waveOperator b cov 1)
      (Subtype.val : {q : ℝ × E // q ∈ {q : ℝ × E | q.2 ≠ 0} ∧ q.1 - ‖q.2‖ = a} → ℝ × E) :=
  isOpticalFunctionOn_fst_sub_norm.isCharacteristicHypersurface_level
    (isNormallyHyperbolic_minkowskiMetric_waveOperator_one b cov) hn a

end TauCeti.NormallyHyperbolicExample
