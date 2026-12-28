/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Schrodinger.Form
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Rellich
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian.OpNorm

/-!
# Schrödinger operators on a vector bundle as self-adjoint operators on `L²` sections

Let `V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
Riemannian manifold `M`, let `∇` be a smooth connection on `V`, with the Sobolev space `H¹(V)` and
its value map `J : H¹(V) → L²(V)`, and let `K` be a smooth section of `End V`. Write

`Q(w, v) = ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV`

for the form of `∇*∇ + K` on `H¹(V)`. This file realizes `∇*∇ + K` as an unbounded operator on
`L²(V)`, the partial linear map `CovariantDerivative.SobolevH1.schrodinger ∇ K`. A pair `(f, g)`
lies on its graph exactly when

`f = J w` for some `w ∈ H¹(V)` with `Q(w, v) = ⟪g, J v⟫_{L²}` for every `v ∈ H¹(V)`

(`CovariantDerivative.SobolevH1.mem_graph_schrodinger_iff`).

**The shift.** The form of `∇*∇ + K + c` is `Q + c ⟪J ·, J ·⟫_{L²}`
(`CovariantDerivative.SobolevH1.shiftedSchrodingerForm`). If `⟪K x v, v⟫ ≥ -k₀ |v|²` for every `x`
and `v`, it is coercive for every `c > k₀`
(`CovariantDerivative.SobolevH1.isCoercive_shiftedSchrodingerForm`). For each `c` for which it is
coercive let `S` be its solution operator along `J` (`IsCoercive.formSolutionOperator`), the inverse
of the realization of `∇*∇ + K + c`. The realization of `∇*∇ + K` is `S⁻¹ - c`, and does not depend
on `c` (`CovariantDerivative.SobolevH1.schrodinger_eq_formOperator`); the definition takes one
such `c`.

## Main definitions

* `CovariantDerivative.SobolevH1.shiftedSchrodingerForm`: the form of `∇*∇ + K + c` on `H¹(V)`.
* `CovariantDerivative.SobolevH1.schrodinger`: the operator `∇*∇ + K` on `L²(V)`.

## Main results

All in the namespace `CovariantDerivative.SobolevH1`, with `S` as above:

* `resolvent_schrodinger_neg`: `(∇*∇ + K + c)⁻¹ = S`.
* `exists_schrodinger_apply_eq_smul_iff_shifted`: the eigenvalues of `∇*∇ + K` are those of the
  realization `S⁻¹` of `∇*∇ + K + c`, minus `c`, with the same eigenvectors.
* `isSelfAdjoint_schrodinger`: it is self-adjoint when every `K x` is symmetric.
* `neg_mul_norm_sq_le_inner_schrodinger`: it is bounded below by `-k₀`.
* `hasCompactResolvent_schrodinger`: it has compact resolvent, for a metric connection over a closed
  manifold, and its spectrum consists of eigenvalues (`mem_spectrum_schrodinger_iff`).
* `schrodinger_toLp_ofSmooth`: on smooth sections it is `CovariantDerivative.smoothSchrodinger`.
* `schrodinger_zero`: for `K = 0` it is the rough Laplacian
  `CovariantDerivative.SobolevH1.roughLaplacian`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter VI, §2 (the representation
  theorems for closed semibounded forms).
* H. B. Lawson, Jr. and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (K : Cₛ^∞⟮I; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯)

-- A smooth metric on the tangent bundle is continuous.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The shifted form -/

/-- The form `(w, v) ↦ ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ + c ⟪w, v⟫ dV` of `∇*∇ + K + c` on `H¹(V)`. -/
def shiftedSchrodingerForm (c : ℝ) : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ :=
  energyForm + endomorphismForm cov K +
    c • ((innerSL ℝ).bilinearComp (toLp cov) (toLp cov) :
      cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ)

variable {cov K} {k₀ c : ℝ}

@[simp]
theorem shiftedSchrodingerForm_apply (w v : cov.SobolevH1) :
    shiftedSchrodingerForm cov K c w v =
      (energyForm + endomorphismForm cov K : cov.SobolevH1 →L[ℝ] cov.SobolevH1 →L[ℝ] ℝ) w v +
        c * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  simp [shiftedSchrodingerForm]

/-- If `⟪K x v, v⟫ ≥ -k₀ |v|²` for every `x` and `v`, then `∫ ⟪K w, w⟫ dV ≥ -k₀ ‖w‖²_{L²}`. -/
theorem neg_mul_norm_sq_le_endomorphismForm_self
    (hK₀ : ∀ x (v : V x), -k₀ * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫_ℝ) (w : cov.SobolevH1) :
    -k₀ * ‖toLp cov w‖ ^ 2 ≤ endomorphismForm cov K w w := by
  induction w using induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | h σ =>
    have h₁ : Continuous fun x ↦ ⟪σ x, σ x⟫_ℝ :=
      σ.contMDiff.continuous.inner_bundle σ.contMDiff.continuous
    have h₂ : Continuous fun x ↦ ⟪K x (σ x), σ x⟫_ℝ := by
      simpa only [ContMDiffSection.clmApply_apply] using
        (K.clmApply σ).contMDiff.continuous.inner_bundle σ.contMDiff.continuous
    rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth, endomorphismForm_ofSmooth,
      ← integral_const_mul]
    refine integral_mono (h₁.integrable_of_compactSpace.const_mul _)
      h₂.integrable_of_compactSpace fun x ↦ ?_
    simpa only [real_inner_self_eq_norm_sq] using hK₀ x (σ x)

/-- **The coercive shift.** If `⟪K x v, v⟫ ≥ -k₀ |v|²` for every `x` and `v`, then the form of
`∇*∇ + K + c` is coercive on `H¹(V)` for every `c > k₀`. -/
theorem isCoercive_shiftedSchrodingerForm
    (hK₀ : ∀ x (v : V x), -k₀ * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫_ℝ) (hc : k₀ < c) :
    IsCoercive (shiftedSchrodingerForm cov K c) := by
  refine ⟨min 1 (c - k₀), lt_min one_pos (sub_pos.2 hc), fun w ↦ ?_⟩
  have h₁ := neg_mul_norm_sq_le_endomorphismForm_self (cov := cov) hK₀ w
  have h₂ := mul_le_mul_of_nonneg_right (min_le_left 1 (c - k₀)) (energyForm_self_nonneg w)
  have h₃ := mul_le_mul_of_nonneg_right (min_le_right 1 (c - k₀)) (sq_nonneg ‖toLp cov w‖)
  rw [mul_assoc, ← sq, norm_sq_eq_energyForm_add, shiftedSchrodingerForm_apply,
    real_inner_self_eq_norm_sq, add_apply, add_apply]
  linarith

variable (cov K) in
/-- Over a compact manifold the form of `∇*∇ + K + c` is coercive on `H¹(V)` for some `c`. -/
theorem exists_isCoercive_shiftedSchrodingerForm :
    ∃ c, IsCoercive (shiftedSchrodingerForm cov K c) := by
  obtain ⟨C, -, hC⟩ := exists_forall_opNorm_le_of_continuous_bundle K.contMDiff.continuous
  refine ⟨C + 1, isCoercive_shiftedSchrodingerForm (fun x v ↦ ?_) (lt_add_one C)⟩
  have h₁ := (abs_le.1 (abs_real_inner_le_norm (K x v) v)).1
  have h₂ := mul_le_mul_of_nonneg_right ((K x).le_of_opNorm_le (hC x) v) (norm_nonneg v)
  linarith

/-! ### The operator -/

variable (cov K) in
/-- **The Schrödinger operator** `∇*∇ + K` of a smooth connection `∇` and a smooth endomorphism
field `K` on a bundle over a compact manifold, as an unbounded operator on `L²(V)`: `S⁻¹ - c`, where
`S` is the solution operator of the form of `∇*∇ + K + c` along the value map `H¹(V) → L²(V)`, for
a `c` for which that form is coercive. Every such `c` gives the same operator
(`CovariantDerivative.SobolevH1.schrodinger_eq_formOperator`). Its graph consists of the pairs
`(J w, g)` with `∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV = ⟪g, J v⟫_{L²}` for every `v ∈ H¹(V)`
(`CovariantDerivative.SobolevH1.mem_graph_schrodinger_iff`). -/
def schrodinger :
    LpSection ℝ F V 2 (riemannianVolume I M) →ₗ.[ℝ] LpSection ℝ F V 2 (riemannianVolume I M) :=
  (exists_isCoercive_shiftedSchrodingerForm cov K).choose_spec.formOperator (toLp cov)
    (exists_isCoercive_shiftedSchrodingerForm cov K).choose

variable [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- **The Schrödinger operator does not depend on the shift.** For every `c` for which the form of
`∇*∇ + K + c` is coercive, with solution operator `S`, the operator `∇*∇ + K` is `S⁻¹ - c`. -/
theorem schrodinger_eq_formOperator (hB : IsCoercive (shiftedSchrodingerForm cov K c)) :
    schrodinger cov K = hB.formOperator (toLp cov) c :=
  IsCoercive.formOperator_eq _ hB denseRange_toLp shiftedSchrodingerForm_apply
    shiftedSchrodingerForm_apply

/-- **The graph of the Schrödinger operator.** `(f, g)` lies on the graph of `∇*∇ + K` exactly when
`f` is the value of some `w ∈ H¹(V)` with `∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV = ⟪g, J v⟫_{L²}` for every
`v ∈ H¹(V)`. -/
theorem mem_graph_schrodinger_iff {f g : LpSection ℝ F V 2 (riemannianVolume I M)} :
    (f, g) ∈ (schrodinger cov K).graph ↔
      ∃ w : cov.SobolevH1, toLp cov w = f ∧
        ∀ v, energyForm w v + endomorphismForm cov K w v = ⟪g, toLp cov v⟫_ℝ := by
  obtain ⟨c, hB⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
  rw [schrodinger_eq_formOperator hB,
    hB.mem_graph_formOperator_iff denseRange_toLp shiftedSchrodingerForm_apply]
  simp only [add_apply]

/-- **The domain of the Schrödinger operator** is the maximal weak domain: `f` lies in it exactly
when `f` is the value of some `w ∈ H¹(V)` for which `v ↦ ∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV` is bounded by a
multiple of the `L²` norm of `v`. -/
theorem mem_domain_schrodinger_iff {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    f ∈ (schrodinger cov K).domain ↔
      ∃ w : cov.SobolevH1, toLp cov w = f ∧
        ∃ C : ℝ, ∀ v, |energyForm w v + endomorphismForm cov K w v| ≤ C * ‖toLp cov v‖ := by
  obtain ⟨c, hB⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
  rw [schrodinger_eq_formOperator hB,
    hB.mem_domain_formOperator_iff denseRange_toLp shiftedSchrodingerForm_apply]
  simp only [add_apply]

/-- Without zeroth-order term the Schrödinger operator is the rough Laplacian. -/
@[simp]
theorem schrodinger_zero : schrodinger cov 0 = roughLaplacian cov := by
  have h (w v : cov.SobolevH1) : endomorphismForm cov 0 w v = 0 := by
    simp [endomorphismForm_apply]
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun ⟨f, g⟩ ↦ ?_)
  simp only [mem_graph_schrodinger_iff, mem_graph_roughLaplacian_iff, h, add_zero]

/-! ### The resolvent -/

/-- If the form of `∇*∇ + K + c` is coercive, `-c` is a resolvent point of `∇*∇ + K`. -/
theorem neg_mem_continuousResolventSet_schrodinger
    (hB : IsCoercive (shiftedSchrodingerForm cov K c)) :
    -c ∈ (schrodinger cov K).continuousResolventSet := by
  rw [schrodinger_eq_formOperator hB]
  exact hB.neg_mem_continuousResolventSet_formOperator denseRange_toLp

/-- **`(∇*∇ + K + c)⁻¹ = S`.** If the form of `∇*∇ + K + c` is coercive, with solution operator `S`
along the value map `H¹(V) → L²(V)`, the resolvent of `∇*∇ + K` at `-c` is `-S`, that is
`(∇*∇ + K + c)⁻¹ = S`. -/
theorem resolvent_schrodinger_neg (hB : IsCoercive (shiftedSchrodingerForm cov K c)) :
    (schrodinger cov K).resolvent (-c) = -hB.formSolutionOperator (toLp cov) := by
  rw [schrodinger_eq_formOperator hB]
  exact hB.resolvent_formOperator_neg denseRange_toLp

/-- **The Schrödinger operator has compact resolvent**, for a metric connection on a bundle over a
closed manifold. -/
theorem hasCompactResolvent_schrodinger [I.Boundaryless] (hcov : cov.IsMetricCompatible) :
    (schrodinger cov K).HasCompactResolvent := by
  obtain ⟨c, hB⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
  rw [schrodinger_eq_formOperator hB]
  exact hB.hasCompactResolvent_formOperator (isCompactOperator_toLp hcov) denseRange_toLp

/-! ### Self-adjointness and lower bound -/

/-- **The Schrödinger operator is self-adjoint** when every `K x` is symmetric. -/
theorem isSelfAdjoint_schrodinger (hK : ∀ x, (K x).toLinearMap.IsSymmetric) :
    IsSelfAdjoint (schrodinger cov K) := by
  obtain ⟨c, hB⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
  rw [schrodinger_eq_formOperator hB]
  refine hB.isSelfAdjoint_formOperator denseRange_toLp shiftedSchrodingerForm_apply fun w v ↦ ?_
  rw [add_apply, add_apply, add_apply, add_apply, energyForm_comm, endomorphismForm_comm hK]

/-- **The Schrödinger operator is bounded below.** If `⟪K x v, v⟫ ≥ -k₀ |v|²` for every `x` and `v`,
then `⟪(∇*∇ + K) f, f⟫_{L²} ≥ -k₀ ‖f‖²_{L²}` for every `f` in its domain. -/
theorem neg_mul_norm_sq_le_inner_schrodinger
    (hK₀ : ∀ x (v : V x), -k₀ * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫_ℝ) (f : (schrodinger cov K).domain) :
    -k₀ * ‖(f : LpSection ℝ F V 2 (riemannianVolume I M))‖ ^ 2 ≤
      ⟪schrodinger cov K f, (f : LpSection ℝ F V 2 (riemannianVolume I M))⟫_ℝ := by
  obtain ⟨w, hw, hQ⟩ := mem_graph_schrodinger_iff.1 ((schrodinger cov K).mem_graph f)
  rw [← hw, ← hQ]
  exact (neg_mul_norm_sq_le_endomorphismForm_self hK₀ w).trans
    (le_add_of_nonneg_left (energyForm_self_nonneg w))

/-! ### Eigenvectors -/

/-- **The eigenvectors of the Schrödinger operator are the weak eigensections.** `f` lies in the
domain of `∇*∇ + K` with `(∇*∇ + K) f = μ f` exactly when `f` is the value of some `w ∈ H¹(V)` with
`∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV = μ ⟪J w, J v⟫_{L²}` for every `v ∈ H¹(V)`. -/
theorem exists_schrodinger_apply_eq_smul_iff {μ : ℝ}
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    (∃ hf : f ∈ (schrodinger cov K).domain, schrodinger cov K ⟨f, hf⟩ = μ • f) ↔
      ∃ w : cov.SobolevH1, toLp cov w = f ∧
        ∀ v, energyForm w v + endomorphismForm cov K w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  rw [LinearPMap.exists_apply_eq_iff_mem_graph, mem_graph_schrodinger_iff]
  refine exists_congr fun w ↦ and_congr_right fun hw ↦ forall_congr' fun v ↦ ?_
  rw [hw, real_inner_smul_left]

/-- **The eigenvalues of `∇*∇ + K` are those of `∇*∇ + K + c`, minus `c`.** Let the form of
`∇*∇ + K + c` be coercive, so that the realization of `∇*∇ + K + c` is the operator of this form
without shift, the inverse of its solution operator. Then `f` is an eigenvector of `∇*∇ + K` for `μ`
exactly when it is an eigenvector of the realization of `∇*∇ + K + c` for `μ + c`. -/
theorem exists_schrodinger_apply_eq_smul_iff_shifted
    (hB : IsCoercive (shiftedSchrodingerForm cov K c)) {μ : ℝ}
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    (∃ hf : f ∈ (schrodinger cov K).domain, schrodinger cov K ⟨f, hf⟩ = μ • f) ↔
      ∃ hf : f ∈ (hB.formOperator (toLp cov) 0).domain,
        hB.formOperator (toLp cov) 0 ⟨f, hf⟩ = (μ + c) • f := by
  rw [LinearPMap.exists_apply_eq_iff_mem_graph, LinearPMap.exists_apply_eq_iff_mem_graph,
    schrodinger_eq_formOperator hB,
    hB.mem_graph_formOperator_iff_formSolutionOperator denseRange_toLp,
    hB.mem_graph_formOperator_iff_formSolutionOperator denseRange_toLp]
  simp only [zero_smul, add_zero, add_smul]

/-- **The spectrum of the Schrödinger operator**, for a metric connection on a bundle over a closed
manifold, consists of its eigenvalues: `μ` lies in it exactly when some nonzero `w ∈ H¹(V)` has
`∫ ⟪∇w, ∇v⟫ + ⟪K w, v⟫ dV = μ ⟪J w, J v⟫_{L²}` for every `v ∈ H¹(V)`. -/
theorem mem_spectrum_schrodinger_iff [I.Boundaryless] (hcov : cov.IsMetricCompatible) {μ : ℝ} :
    μ ∈ (schrodinger cov K).spectrum ↔
      ∃ w : cov.SobolevH1, w ≠ 0 ∧
        ∀ v, energyForm w v + endomorphismForm cov K w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  obtain ⟨c, hB⟩ := exists_isCoercive_shiftedSchrodingerForm cov K
  rw [schrodinger_eq_formOperator hB, hB.mem_spectrum_formOperator_iff
    (isCompactOperator_toLp hcov) denseRange_toLp shiftedSchrodingerForm_apply]
  simp only [add_apply]

/-! ### Smooth sections -/

section Smooth

variable [I.Boundaryless]

/-- **The Schrödinger operator on smooth sections.** For a metric connection `∇` on a bundle over a
closed manifold, the value of every smooth section `σ` lies in the domain of `∇*∇ + K`, where its
image is the value of `∇*∇ σ + K σ`. -/
theorem mem_graph_schrodinger_toLp_ofSmooth (hcov : cov.IsMetricCompatible) (σ : Cₛ^∞⟮I; F, V⟯) :
    (toLp cov (ofSmooth cov σ), toLp cov (ofSmooth cov (cov.smoothSchrodinger K σ))) ∈
      (schrodinger cov K).graph :=
  mem_graph_schrodinger_iff.2
    ⟨ofSmooth cov σ, rfl, energyForm_add_endomorphismForm_ofSmooth_left hcov σ⟩

/-- For a metric connection on a bundle over a closed manifold, the value of every smooth section
lies in the domain of the Schrödinger operator. -/
theorem toLp_ofSmooth_mem_domain_schrodinger (hcov : cov.IsMetricCompatible) (σ : Cₛ^∞⟮I; F, V⟯) :
    toLp cov (ofSmooth cov σ) ∈ (schrodinger cov K).domain :=
  LinearPMap.mem_domain_of_mem_graph (mem_graph_schrodinger_toLp_ofSmooth hcov σ)

/-- For a metric connection on a bundle over a closed manifold, the Schrödinger operator sends the
value of a smooth section `σ` to the value of `∇*∇ σ + K σ`. -/
theorem schrodinger_toLp_ofSmooth (hcov : cov.IsMetricCompatible) (σ : Cₛ^∞⟮I; F, V⟯) :
    schrodinger cov K
        ⟨toLp cov (ofSmooth cov σ), toLp_ofSmooth_mem_domain_schrodinger hcov σ⟩ =
      toLp cov (ofSmooth cov (cov.smoothSchrodinger K σ)) :=
  (schrodinger cov K).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    (mem_graph_schrodinger_toLp_ofSmooth hcov σ) rfl

end Smooth

end CovariantDerivative.SobolevH1
