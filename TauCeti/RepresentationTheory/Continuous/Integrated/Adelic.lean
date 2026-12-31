/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Topology
public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Basic
public import TauCeti.RepresentationTheory.Continuous.Integrated.LocallyConstant
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
public import TauCeti.RepresentationTheory.Continuous.StronglyContinuous
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.RepresentationTheory.Continuous.Integrated.Garding
import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.FixedSupport
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Adelic test functions acting on a Banach representation

Let `G` be a real Lie group and `Gf` a topological group, for instance the archimedean points and
the finite-adelic points of a reductive group. Let `π` be a strongly continuous representation of
`G × Gf` on a complex Banach space `V`, and let `μ` and `m` be measures on `G` and `Gf` that are
finite on compact sets. An adelic test function `F` in `C_c^∞(G) ⊗ C_c^∞(Gf)` acts on `V` by the
**integrated operator**

`π(F) v = ∫ p, F p • π p v ∂(μ × m)`.

Suppose first that `μ` and `m` are s-finite. On a pure tensor `π(F)` is the composition of the two
commuting operators given by the archimedean and the finite variable, `π(a ⊗ f) = π(a) ∘ π(f)`. The
map `F ↦ π(F)` is continuous for the LF topology on the test functions and the operator norm. If
both measures are left invariant and `Gf` is Hausdorff, it turns convolution into composition. The
normalized indicator `e_J` of a compact open subgroup `J` of `Gf` is not an adelic test function if
`G` has positive dimension, but `e_J * F` and `F * e_J` are. If `m` is left invariant and `Gf` is
Hausdorff, they act by `π(e_J) ∘ π(F)` and `π(F) ∘ π(e_J)`, where `π(e_J)` is the projection onto
the `J`-fixed vectors. The vector `π(F) v` is smooth for `G` if `μ` is left invariant and `G` is
Hausdorff and locally compact. If `G` is finite dimensional, `Gf` is locally profinite, `m` is a
Haar measure and `μ` is positive on nonempty open sets, then every `v` is a limit of vectors
`π(F) v`.

Without the assumption that the measures are s-finite, `π(F) v` is fixed by an open subgroup of `Gf`
if `m` is left invariant. If `G` is finite dimensional and Hausdorff and `Gf` is locally profinite,
then the vectors that are smooth for `G` and fixed by some compact open subgroup of `Gf` are dense.

## Main definitions

* `ContRepresentation.adelicIntegratedOperator π hπ μ m`: the integrated operator `F ↦ π(F)`, a
  linear map from the adelic test functions to the bounded operators on `V`.

## Main results

The measures are s-finite, except in the statements on the adjoint and on invariants under
subgroups of `Gf`, and in the density theorem, which mentions no measure.

* `ContRepresentation.adelicIntegratedOperator_tmul`: `π(a ⊗ f) = π(a) ∘ π(f)`.
* `ContRepresentation.continuous_adelicIntegratedOperator`: `F ↦ π(F)` is continuous.
* `ContRepresentation.adelicIntegratedOperator_convolution`: `π(F * F') = π(F) ∘ π(F')` for
  left-invariant measures and `Gf` Hausdorff.
* `ContRepresentation.adelicIntegratedOperator_finiteConvolutionLeft`,
  `ContRepresentation.adelicIntegratedOperator_finiteConvolutionRight`: `π(k * F) = π(k) ∘ π(F)`
  and `π(F * k) = π(F) ∘ π(k)` for a test function `k` on `Gf`, for instance `k = e_J`, if `m` is
  left invariant and `Gf` is Hausdorff.
* `ContRepresentation.IsUnitary.adjoint_adelicIntegratedOperator`: `π(F)† = π(F^*)` for a unitary
  representation and inversion-invariant measures.
* `ContRepresentation.isLieSmoothVector_adelicIntegratedOperator`: `π(F) v` is smooth for `G` if `μ`
  is left invariant and `G` is Hausdorff and locally compact.
* `ContRepresentation.adelicIntegratedOperator_mem_invariants`: `π(F) v` is fixed by a subgroup `J`
  of `Gf` if `m` is left invariant and `F` is invariant under left translation by `J`. By
  `ContRepresentation.exists_openSubgroup_adelicIntegratedOperator_mem_invariants` some open
  subgroup that depends only on `F` fixes every `π(F) v`.
* `ContRepresentation.mem_closure_range_adelicIntegratedOperator`: `v` is a limit of vectors
  `π(F) v` if `G` is finite dimensional, `Gf` is locally profinite, `m` is a Haar measure and `μ` is
  positive on nonempty open sets.
* `ContRepresentation.dense_setOf_isLieSmoothVector_and_exists_mem_invariants`: the vectors that are
  smooth for `G` and fixed by a compact open subgroup of `Gf` are dense if `G` is finite dimensional
  and Hausdorff and `Gf` is locally profinite.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.
-/

public section

noncomputable section

open LocallyConstant MeasureTheory Set TauCeti TauCeti.AdelicTestFunction Topology
open scoped ContDiff Manifold TensorProduct

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [MeasurableSpace Gf] [OpensMeasurableSpace Gf]
  [SecondCountableTopologyEither G Gf]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (π : ContRepresentation ℂ (G × Gf) V) (hπ : ∀ v, Continuous fun p ↦ π p v)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (m : Measure Gf) [IsFiniteMeasureOnCompacts m]

/-- The **integrated operator** of a strongly continuous representation of `G × Gf` on a complex
Banach space for adelic test functions: `π(F) v = ∫ p, F p • π p v ∂(μ.prod m)`. -/
def adelicIntegratedOperator : AdelicTestFunction I G Gf →ₗ[ℂ] V →L[ℂ] V :=
  integratedOperatorCc π hπ (μ.prod m) ∘ₗ
    AdelicTestFunction.toCompactlySupportedContinuousMap I G Gf

/-- The integrated operator of an adelic test function is that of the underlying compactly
supported continuous function on `G × Gf`. -/
theorem adelicIntegratedOperator_eq_integratedOperatorCc (F : AdelicTestFunction I G Gf) :
    adelicIntegratedOperator π hπ μ m F =
      integratedOperatorCc π hπ (μ.prod m)
        (AdelicTestFunction.toCompactlySupportedContinuousMap I G Gf F) :=
  (rfl)

/-- The integrated operator is integration of the orbit against the function on `G × Gf`. -/
theorem adelicIntegratedOperator_apply (F : AdelicTestFunction I G Gf) (v : V) :
    adelicIntegratedOperator π hπ μ m F v =
      ∫ p, toFunction I G Gf F p • π p v ∂(μ.prod m) := by
  simp [adelicIntegratedOperator_eq_integratedOperatorCc, integratedOperatorCc_apply]

/-- `‖π(F)‖ ≤ C * ∫ ‖F‖ d(μ × m)` when `‖π p‖ ≤ C` on a set containing the support of `F`. -/
theorem norm_adelicIntegratedOperator_le (F : AdelicTestFunction I G Gf) {K : Set (G × Gf)}
    (hK : tsupport (toFunction I G Gf F) ⊆ K) {C : ℝ} (hC : ∀ p ∈ K, ‖(π p : V →L[ℂ] V)‖ ≤ C) :
    ‖adelicIntegratedOperator π hπ μ m F‖ ≤ C * ∫ p, ‖toFunction I G Gf F p‖ ∂(μ.prod m) := by
  simpa [adelicIntegratedOperator_eq_integratedOperatorCc] using
    norm_integratedOperatorCc_le π hπ (μ.prod m)
      (AdelicTestFunction.toCompactlySupportedContinuousMap I G Gf F) (by simpa using hK) hC

/-! ### Pure tensors and continuity -/

omit [MeasurableSpace Gf] [OpensMeasurableSpace Gf] [SecondCountableTopologyEither G Gf] in
/-- The operators `π (1, h)` commute with the integrated operators of the archimedean variable. -/
private theorem comp_lieIntegratedOperator_restrict_inl (h : Gf) (a : LieTestFunction I G) :
    π (1, h) ∘L lieIntegratedOperator (π.restrict (.inl G Gf))
        (continuous_restrict_apply hπ (.prodMk_left 1)) μ a =
      lieIntegratedOperator (π.restrict (.inl G Gf))
        (continuous_restrict_apply hπ (.prodMk_left 1)) μ a ∘L π (1, h) := by
  let T : π.restrict (.inl G Gf) →ⁱL π.restrict (.inl G Gf) :=
    ⟨π (1, h), fun g ↦ ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, restrict_apply, MonoidHom.inl_apply,
        ← mul_apply_eq_comp, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]⟩
  simpa only [lieIntegratedOperator_eq_integratedOperatorCc] using
    T.comp_integratedOperatorCc μ _ _ (LieTestFunction.toCompactlySupportedContinuousMap I G a)

section SFinite

variable [SFinite μ] [SFinite m]

/-- **A pure tensor acts by the composition of the two operators**: `π(a ⊗ f) = π(a) ∘ π(f)`. -/
@[simp]
theorem adelicIntegratedOperator_tmul (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    adelicIntegratedOperator π hπ μ m (a ⊗ₜ[ℂ] f) =
      lieIntegratedOperator (π.restrict (.inl G Gf))
          (continuous_restrict_apply hπ (.prodMk_left 1)) μ a ∘L
        locallyConstantIntegratedOperator (π.restrict (.inr G Gf))
          (continuous_restrict_apply hπ (.prodMk_right 1)) m f := by
  ext v
  have hint := integrable_compactlySupported_smul π hπ (μ.prod m)
    (AdelicTestFunction.toCompactlySupportedContinuousMap I G Gf (a ⊗ₜ[ℂ] f)) v
  simp only [coe_toCompactlySupportedContinuousMap] at hint
  rw [adelicIntegratedOperator_apply, integral_prod _ hint, ContinuousLinearMap.comp_apply,
    lieIntegratedOperator_apply]
  congr 1 with g
  rw [locallyConstantIntegratedOperator_eq_integratedOperatorCc, integratedOperatorCc_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_compactlySupported_smul
      (π.restrict (.inr G Gf))
      (continuous_restrict_apply hπ (.prodMk_right 1)) m _ v), ← integral_smul]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  have hπ' : π (g, h) v = π (g, 1) (π (1, h) v) := by rw [← mul_apply_eq_comp, ← map_mul]; simp
  simp [mul_smul, hπ']

/-- The two operators in `adelicIntegratedOperator_tmul` commute: `π(a ⊗ f) = π(f) ∘ π(a)`. -/
theorem adelicIntegratedOperator_tmul' (a : LieTestFunction I G)
    (f : compactlySupported ℂ Gf ℂ) :
    adelicIntegratedOperator π hπ μ m (a ⊗ₜ[ℂ] f) =
      locallyConstantIntegratedOperator (π.restrict (.inr G Gf))
          (continuous_restrict_apply hπ (.prodMk_right 1)) m f ∘L
        lieIntegratedOperator (π.restrict (.inl G Gf))
          (continuous_restrict_apply hπ (.prodMk_left 1)) μ a := by
  let T : π.restrict (.inr G Gf) →ⁱL π.restrict (.inr G Gf) :=
    ⟨lieIntegratedOperator (π.restrict (.inl G Gf))
      (continuous_restrict_apply hπ (.prodMk_left 1)) μ a,
      fun h ↦ (comp_lieIntegratedOperator_restrict_inl π hπ μ h a).symm⟩
  rw [adelicIntegratedOperator_tmul]
  simpa only [locallyConstantIntegratedOperator_eq_integratedOperatorCc] using
    T.comp_integratedOperatorCc m _ _
      (compactlySupported.toCompactlySupportedContinuousMap ℂ Gf ℂ f)

/-- **The integrated action is continuous**: `F ↦ π(F)` is continuous from the adelic test functions
with their LF topology to the bounded operators with the norm topology. -/
theorem continuous_adelicIntegratedOperator [LieGroup I ∞ G] :
    Continuous (adelicIntegratedOperator (I := I) π hπ μ m) := by
  refine (AdelicTestFunction.continuous_iff_continuous_tmul _).2 fun f ↦ ?_
  simp only [adelicIntegratedOperator_tmul]
  exact (continuous_lieIntegratedOperator _ _ μ).clm_comp_const _

end SFinite

/-! ### Convolution and adjoints -/

section Convolution

variable [IsTopologicalGroup Gf] [T2Space Gf] [BorelSpace Gf] [SFinite μ]
  [SFinite m] [m.IsMulLeftInvariant]

/-- **Convolution acts by composition**: `π(F * F') = π(F) ∘ π(F')`. -/
theorem adelicIntegratedOperator_convolution [LieGroup I ∞ G] [MeasurableMul G]
    [μ.IsMulLeftInvariant] (F F' : AdelicTestFunction I G Gf) :
    adelicIntegratedOperator π hπ μ m (convolution μ (.ofMeasureRCLike ℂ m) F F') =
      adelicIntegratedOperator π hπ μ m F ∘L adelicIntegratedOperator π hπ μ m F' := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  simp only [adelicIntegratedOperator_eq_integratedOperatorCc]
  exact integratedOperatorCc_eq_comp_of_mconvolution π hπ (μ.prod m) fun p ↦ by
    simp [toFunction_convolution_ofMeasureRCLike, mconvolution_def]

/-- Left convolution by a test function `k` on `Gf` acts by `π(k * F) = π(k) ∘ π(F)`. For
`k = e_J` this is the left finite idempotent `F ↦ e_J * F`. -/
theorem adelicIntegratedOperator_finiteConvolutionLeft (k : compactlySupported ℂ Gf ℂ)
    (F : AdelicTestFunction I G Gf) :
    adelicIntegratedOperator π hπ μ m (finiteConvolutionLeft (.ofMeasureRCLike ℂ m) k F) =
      locallyConstantIntegratedOperator (π.restrict (.inr G Gf))
        (continuous_restrict_apply hπ (.prodMk_right 1)) m k ∘L
          adelicIntegratedOperator π hπ μ m F := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    rw [finiteConvolutionLeft_tmul, adelicIntegratedOperator_tmul', adelicIntegratedOperator_tmul',
      locallyConstantIntegratedOperator_convolution, ContinuousLinearMap.comp_assoc]
  | add F F' h h' => simp only [map_add, h, h', ContinuousLinearMap.comp_add]

/-- Right convolution by a test function `k` on `Gf` acts by `π(F * k) = π(F) ∘ π(k)`. For
`k = e_J` this is the right finite idempotent `F ↦ F * e_J`. -/
theorem adelicIntegratedOperator_finiteConvolutionRight (k : compactlySupported ℂ Gf ℂ)
    (F : AdelicTestFunction I G Gf) :
    adelicIntegratedOperator π hπ μ m (finiteConvolutionRight (.ofMeasureRCLike ℂ m) k F) =
      adelicIntegratedOperator π hπ μ m F ∘L locallyConstantIntegratedOperator
        (π.restrict (.inr G Gf)) (continuous_restrict_apply hπ (.prodMk_right 1)) m k := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    rw [finiteConvolutionRight_tmul, adelicIntegratedOperator_tmul, adelicIntegratedOperator_tmul,
      locallyConstantIntegratedOperator_convolution, ContinuousLinearMap.comp_assoc]
  | add F F' h h' => simp only [map_add, h, h', ContinuousLinearMap.add_comp]

end Convolution

/-- **The adjoint of an integrated operator.** For a unitary representation and inversion-invariant
measures, `π(F)† = π(F^*)` with `F^* p = conj (F p⁻¹)`. -/
theorem IsUnitary.adjoint_adelicIntegratedOperator [LieGroup I ∞ G] [ContinuousInv Gf]
    [MeasurableInv G] [MeasurableInv Gf] [μ.IsInvInvariant] [m.IsInvInvariant] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {σ : ContRepresentation ℂ (G × Gf) W} (hu : IsUnitary σ) (hσ : ∀ w, Continuous fun p ↦ σ p w)
    (F : AdelicTestFunction I G Gf) :
    ContinuousLinearMap.adjoint (adelicIntegratedOperator σ hσ μ m F) =
      adelicIntegratedOperator σ hσ μ m (involution I G Gf F) := by
  simp only [adelicIntegratedOperator_eq_integratedOperatorCc]
  exact hu.adjoint_integratedOperatorCc (μ.prod m) hσ fun p ↦ by simp

/-! ### Smoothness and approximation -/

/-- **Smoothing in the archimedean variable.** For a left-invariant measure `μ`, the vector `π(F) v`
is smooth for the action of `G`. -/
theorem isLieSmoothVector_adelicIntegratedOperator [LieGroup I ∞ G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableMul G] [SFinite μ] [SFinite m] [μ.IsMulLeftInvariant]
    (F : AdelicTestFunction I G Gf) (v : V) :
    IsLieSmoothVector I (π.restrict (.inl G Gf)) (adelicIntegratedOperator π hπ μ m F v) := by
  rw [← mem_lieSmoothVectors]
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    rw [adelicIntegratedOperator_tmul, ContinuousLinearMap.comp_apply]
    exact (mem_lieSmoothVectors I _).2 <| isLieSmoothVector_lieIntegratedOperator
      (π.restrict (.inl G Gf)) (continuous_restrict_apply hπ (.prodMk_left 1)) μ a _
  | add F F' h h' =>
    rw [map_add]
    exact add_mem h h'

/-- If `m` is left invariant and `F` is invariant under left translation of the finite variable by a
subgroup `J` of `Gf`, then `J` fixes every vector `π(F) v`. -/
theorem adelicIntegratedOperator_mem_invariants [MeasurableMul Gf] [m.IsMulLeftInvariant]
    {J : Subgroup Gf} {F : AdelicTestFunction I G Gf}
    (hF : ∀ u ∈ J, ∀ g h, toFunction I G Gf F (g, u * h) = toFunction I G Gf F (g, h)) (v : V) :
    adelicIntegratedOperator π hπ μ m F v ∈
      ((π.restrict (.inr G Gf)).restrict J.subtype).invariants := by
  refine mem_invariants_restrict.2 fun u hu ↦ ?_
  have hu' : MeasurePreserving ((1, u) * · : G × Gf → G × Gf) (μ.prod m) (μ.prod m) := by
    simpa [Prod.map_def, Prod.mul_def] using
      (MeasurePreserving.id μ).prodMap_of_sfinite_imp (measurePreserving_mul_left m u) id
  rw [adelicIntegratedOperator_eq_integratedOperatorCc]
  exact apply_integratedOperatorCc_eq_self π hπ (μ.prod m) hu'
    (fun p ↦ by simpa [Prod.mul_def] using hF u hu p.1 p.2) v

/-- **Smoothing in the finite variable.** For a left-invariant measure `m`, some open subgroup of
`Gf` that depends only on `F` fixes every vector `π(F) v`. -/
theorem exists_openSubgroup_adelicIntegratedOperator_mem_invariants [IsTopologicalGroup Gf]
    [MeasurableMul Gf] [m.IsMulLeftInvariant] (F : AdelicTestFunction I G Gf) :
    ∃ J : OpenSubgroup Gf, ∀ v, adelicIntegratedOperator π hπ μ m F v ∈
      ((π.restrict (.inr G Gf)).restrict (J : Subgroup Gf).subtype).invariants := by
  obtain ⟨J, hJ⟩ := exists_openSubgroup_forall_toFunction_eq F
  exact ⟨J, adelicIntegratedOperator_mem_invariants π hπ μ m fun u hu g h ↦ (hJ u hu g h).1⟩

/-- **Approximation by test functions.** If `G` is finite dimensional, `Gf` is locally profinite,
`m` is a Haar measure and `μ` is positive on nonempty open sets, both s-finite, then every vector
`v` is a limit of vectors `π(F) v`. -/
theorem mem_closure_range_adelicIntegratedOperator [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [NonarchimedeanGroup Gf]
    [WeaklyLocallyCompactSpace Gf] [MeasurableSpace Gf] [BorelSpace Gf]
    [SecondCountableTopologyEither G Gf] (π : ContRepresentation ℂ (G × Gf) V)
    (hπ : ∀ v, Continuous fun p ↦ π p v) [μ.IsOpenPosMeasure] [SFinite μ] (m : Measure Gf)
    [m.IsHaarMeasure] [SFinite m] (v : V) :
    v ∈ closure (range fun F : AdelicTestFunction I G Gf ↦
      adelicIntegratedOperator π hπ μ m F v) := by
  refine Metric.mem_closure_range_iff.2 fun ε hε ↦ ?_
  obtain ⟨J, hJ, h⟩ := exists_norm_locallyConstantIntegratedOperator_normalizedIndicator_sub_lt
    (π.restrict (.inr G Gf)) (continuous_restrict_apply hπ (.prodMk_right 1)) m v (half_pos hε)
  obtain ⟨U, hU⟩ := (Metric.tendsto_nhds.1
    (tendsto_lieIntegratedOperator_smoothApproximateIdentity I (π := π.restrict (.inl G Gf))
      (continuous_restrict_apply hπ (.prodMk_left 1)) μ
      (locallyConstantIntegratedOperator (π.restrict (.inr G Gf))
        (continuous_restrict_apply hπ (.prodMk_right 1)) m (HeckeAlgebra.normalizedIndicator _ J hJ
          (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ m J hJ)).toCompactlySupported v))
    (ε / 2) (half_pos hε)).exists
  refine ⟨LieTestFunction.smoothApproximateIdentity I μ U ⊗ₜ[ℂ] (HeckeAlgebra.normalizedIndicator _
    J hJ (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ m J hJ)).toCompactlySupported, ?_⟩
  rw [← dist_eq_norm] at h
  rw [adelicIntegratedOperator_tmul, dist_comm]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hU h).trans_eq (add_halves ε))

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- **Smooth vectors of finite level are dense**: if `G` is finite dimensional and Hausdorff and
`Gf` is locally profinite, the vectors that are smooth for `G` and fixed by some compact open
subgroup of `Gf` are dense. -/
theorem dense_setOf_isLieSmoothVector_and_exists_mem_invariants [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] [T2Space G] {Gf : Type*} [TopologicalSpace Gf] [Group Gf]
    [NonarchimedeanGroup Gf] [WeaklyLocallyCompactSpace Gf] (π : ContRepresentation ℂ (G × Gf) V)
    (hπ : ∀ v, Continuous fun p ↦ π p v) :
    Dense {v : V | IsLieSmoothVector I (π.restrict (.inl G Gf)) v ∧
      ∃ J : OpenSubgroup Gf, IsCompact (J : Set Gf) ∧
        v ∈ ((π.restrict (.inr G Gf)).restrict (J : Subgroup Gf).subtype).invariants} := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  borelize G
  have hinl := continuous_restrict_apply (φ := .inl G Gf) hπ (.prodMk_left 1)
  refine dense_closure.1 ((dense_setOf_exists_isCompact_mem_invariants_restrict
    (π.restrict (.inr G Gf)) (continuous_restrict_apply hπ (.prodMk_right 1))).mono ?_)
  rintro v ⟨J, hJ, hv⟩
  refine mem_closure_of_tendsto
    (tendsto_lieIntegratedOperator_smoothApproximateIdentity I hinl Measure.haar v)
    (.of_forall fun U ↦ ⟨isLieSmoothVector_lieIntegratedOperator _ hinl _ _ v, J, hJ, ?_⟩)
  rw [mem_invariants_restrict] at hv ⊢
  intro u hu
  have hu' : π (1, u) v = v := by simpa using hv u hu
  simpa [hu'] using congr($(comp_lieIntegratedOperator_restrict_inl π hπ Measure.haar u
    (LieTestFunction.smoothApproximateIdentity I Measure.haar U)) v)

end ContRepresentation
