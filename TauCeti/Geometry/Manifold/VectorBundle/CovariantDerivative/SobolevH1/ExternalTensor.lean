/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.ExternalTensor
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Volume
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# `H¹` sections of an external tensor product

Let `M` and `N` be compact manifolds with smooth Riemannian metrics, give `M × N` the product
metric, and let `∇¹` and `∇²` be smooth connections on vector bundles `V → M` and `W → N` with
smooth fibre metrics. The external tensor product `V ⊠ W` over `M × N`, with the tensor product
fibre metric `⟪v ⊗ w, v' ⊗ w'⟫ = ⟪v, v'⟫ ⟪w, w'⟫`, carries the external tensor product connection
`∇¹ ⊠ ∇²` (`CovariantDerivative.externalTensor`), and so has the Sobolev space `H¹(V ⊠ W)` of that
connection (`CovariantDerivative.SobolevH1`). This file shows that the tensor product of sections,
`(s ⊗ t)(x, y) = s x ⊗ t y`, extends from smooth sections to a bounded bilinear map

`H¹(V) × H¹(W) → H¹(V ⊠ W)`

(`CovariantDerivative.SobolevH1.externalTensor`), and computes the `L²` and `H¹` inner products
of its values. Along `M` the connection `∇¹ ⊠ ∇²` differentiates only the first factor and along
`N` only the second (`CovariantDerivative.externalTensor_tmul_apply_mk_zero`,
`CovariantDerivative.externalTensor_tmul_apply_zero_mk`). With an orthonormal basis of
`T(M × N)` made of orthonormal bases of the two factors, the pointwise energy of pure tensors is

`⟪∇(s ⊗ t), ∇(s' ⊗ t')⟫ = ⟪∇s, ∇s'⟫ ⟪t, t'⟫ + ⟪s, s'⟫ ⟪∇t, ∇t'⟫`

(`CovariantDerivative.innerCovariantDerivative_externalTensor_tmul`). Integrating against the
Riemannian volume of `M × N`, which is the product of the volumes (`TauCeti.riemannianVolume_prod`),
gives, for `u, u' ∈ H¹(V)` and `v, v' ∈ H¹(W)` with values `[u]` in `L²`,

* `[u ⊗ v](x, y) = [u](x) ⊗ [v](y)`, that is, `[u ⊗ v]` is the pointwise tensor
  `TauCeti.LpSection.prodTmul [u] [v]` of `L²` sections, transported along
  `TauCeti.riemannianVolume_prod` (`CovariantDerivative.SobolevH1.toLp_externalTensor`,
  `CovariantDerivative.SobolevH1.toLp_externalTensor_ae_eq`);
* `⟪[u ⊗ v], [u' ⊗ v']⟫_{L²} = ⟪[u], [u']⟫_{L²} ⟪[v], [v']⟫_{L²}`
  (`CovariantDerivative.SobolevH1.inner_toLp_externalTensor`);
* `Q(u ⊗ v, u' ⊗ v') = Q(u, u') ⟪[v], [v']⟫_{L²} + ⟪[u], [u']⟫_{L²} Q(v, v')` for the energy forms
  `Q` (`CovariantDerivative.SobolevH1.energyForm_externalTensor`);
* `⟪u ⊗ v, u' ⊗ v'⟫_{H¹} + ⟪[u ⊗ v], [u' ⊗ v']⟫_{L²}`
  `= ⟪u, u'⟫_{H¹} ⟪[v], [v']⟫_{L²} + ⟪[u], [u']⟫_{L²} ⟪v, v'⟫_{H¹}`
  (`CovariantDerivative.SobolevH1.inner_externalTensor_add_inner_toLp`).

The last identity says that on pure tensors the square of the norm of the intersection of the
completed tensor products `H¹(V) ⊗̂ L²(W)` and `L²(V) ⊗̂ H¹(W)` is the `H¹` norm squared plus the
`L²` norm squared:
`‖u ⊗ [v]‖²_{H¹ ⊗̂ L²} + ‖[u] ⊗ v‖²_{L² ⊗̂ H¹} = ‖u ⊗ v‖²_{H¹} + ‖[u ⊗ v]‖²_{L²}`. Since
`‖[w]‖_{L²} ≤ ‖w‖_{H¹}` (`CovariantDerivative.SobolevH1.norm_toLp_le`), the intersection norm and
the `H¹` norm of `V ⊠ W` are equivalent on pure tensors, within a factor of `√2`. In particular
`‖u ⊗ v‖_{H¹} ≤ ‖u‖_{H¹} ‖v‖_{H¹}` (`CovariantDerivative.SobolevH1.norm_externalTensor_le`). These
identities are the bundle form of the comparison of `H¹` of a product with the common domain of the
amplified operators `D_P ⊗ 1` and `1 ⊗ D_Q` of the two factors, as needed for the external product
of two elliptic operators. In
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor.Density`,
pure tensors are shown to be dense in `H¹(V ⊠ W)`
(`CovariantDerivative.SobolevH1.dense_span_ofSmooth_externalTensor`). Separately, for metric
connections, an eigensection expansion places `H¹(V ⊠ W)` inside the intersection of the two
tensor products (`CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp`,
`CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`). For functions the
full comparison is `TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`.

If the values of `uᵢ ∈ H¹(V)` and `vⱼ ∈ H¹(W)` form Hilbert bases `b` of `L²(V)` and `b'` of
`L²(W)`, the values of the products `uᵢ ⊗ vⱼ` form the Hilbert basis of `L²(V ⊠ W)` obtained from
`b ⊗ b'` through `TauCeti.LpSection.completedTensorProdEquiv`
(`CovariantDerivative.SobolevH1.toLp_externalTensor_eq_mapₗᵢ_tensorProduct`).

## The construction

For a fixed smooth section `s` of `V`, the bound `‖s ⊗ t‖_{H¹} ≤ ‖s‖_{H¹} ‖t‖_{H¹}` on smooth
sections `t` of `W` extends `t ↦ s ⊗ t` to a continuous linear map on `H¹(W)` of norm at most
`‖s‖_{H¹}` (`LinearMap.extendOfNorm`). These maps depend linearly on `s`, by uniqueness of the
extension, so the same bound extends `s ↦ (s ⊗ ·)` to `H¹(V)`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators and their form domains).
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace TensorProduct TauCeti

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)

namespace SobolevH1

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] [IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContinuousRiemannianBundle F V]
  [ContMDiffVectorBundle ∞ G W J] [IsContMDiffRiemannianBundle J ∞ G W]
  [IsContinuousRiemannianBundle G W]
  [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)]
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- A smooth metric on the tangent bundle of `M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLeft :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of `N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRight :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- The product of a function of `x` and a function of `y` integrates over `M × N` to the product
of the integrals, since the Riemannian volume of `M × N` is the product of the volumes. -/
private theorem integral_mul_prod (f : M → ℝ) (g : N → ℝ) :
    ∫ p, f p.1 * g p.2 ∂riemannianVolume (I.prod J) (M × N) =
      (∫ x, f x ∂riemannianVolume I M) * ∫ y, g y ∂riemannianVolume J N := by
  rw [riemannianVolume_prod, integral_prod_mul]

omit [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N] in
/-- Almost everywhere for the Riemannian volume of `M × N` is almost everywhere for the product of
the volumes. Stated for the filters, so that it rewrites goals whose types mention the volume. -/
private theorem ae_riemannianVolume_prod :
    ae (riemannianVolume (I.prod J) (M × N)) =
      ae ((riemannianVolume I M).prod (riemannianVolume J N)) := by
  rw [riemannianVolume_prod]

/-- The `L²` inner product of the values of two external tensor products of smooth sections is
`⟪s, s'⟫_{L²} ⟪t, t'⟫_{L²}`. -/
private theorem inner_toLp_ofSmooth_externalTensor (s s' : Cₛ^∞⟮I; F, V⟯)
    (t t' : Cₛ^∞⟮J; G, W⟯) :
    ⟪toLp _ (ofSmooth (cov₁.externalTensor cov₂) (s.externalTensor t)),
        toLp _ (ofSmooth (cov₁.externalTensor cov₂) (s'.externalTensor t'))⟫_ℝ =
      ⟪toLp cov₁ (ofSmooth cov₁ s), toLp cov₁ (ofSmooth cov₁ s')⟫_ℝ *
        ⟪toLp cov₂ (ofSmooth cov₂ t), toLp cov₂ (ofSmooth cov₂ t')⟫_ℝ := by
  simp only [inner_toLp_ofSmooth, ContMDiffSection.externalTensor_apply,
    ExternalTensor.inner_tmul]
  exact integral_mul_prod (fun x ↦ ⟪s x, s' x⟫_ℝ) fun y ↦ ⟪t y, t' y⟫_ℝ

/-- The energy of two external tensor products of smooth sections is
`Q(s, s') ⟪t, t'⟫_{L²} + ⟪s, s'⟫_{L²} Q(t, t')`. -/
private theorem energyForm_ofSmooth_externalTensor (s s' : Cₛ^∞⟮I; F, V⟯)
    (t t' : Cₛ^∞⟮J; G, W⟯) :
    energyForm (ofSmooth (cov₁.externalTensor cov₂) (s.externalTensor t))
        (ofSmooth (cov₁.externalTensor cov₂) (s'.externalTensor t')) =
      energyForm (ofSmooth cov₁ s) (ofSmooth cov₁ s') *
          ⟪toLp cov₂ (ofSmooth cov₂ t), toLp cov₂ (ofSmooth cov₂ t')⟫_ℝ +
        ⟪toLp cov₁ (ofSmooth cov₁ s), toLp cov₁ (ofSmooth cov₁ s')⟫_ℝ *
          energyForm (ofSmooth cov₂ t) (ofSmooth cov₂ t') := by
  -- The pointwise energy splits into two products of a function of `x` and a function of `y`.
  have h (p : M × N) : (cov₁.externalTensor cov₂).innerCovariantDerivative
      (s.externalTensor t) (s'.externalTensor t') p =
        cov₁.innerCovariantDerivative s s' p.1 * ⟪t p.2, t' p.2⟫_ℝ +
          ⟪s p.1, s' p.1⟫_ℝ * cov₂.innerCovariantDerivative t t' p.2 := by
    rw [funext (s.externalTensor_apply t), funext (s'.externalTensor_apply t')]
    exact innerCovariantDerivative_externalTensor_tmul cov₁ cov₂
      ((s.contMDiff p.1).mdifferentiableAt (by simp))
      ((s'.contMDiff p.1).mdifferentiableAt (by simp))
      ((t.contMDiff p.2).mdifferentiableAt (by simp))
      ((t'.contMDiff p.2).mdifferentiableAt (by simp))
  have hint {f : M → ℝ} {g : N → ℝ} (hf : Continuous f) (hg : Continuous g) :
      Integrable (fun p : M × N ↦ f p.1 * g p.2) (riemannianVolume (I.prod J) (M × N)) :=
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).integrable_of_compactSpace
  have hs : Continuous fun x ↦ ⟪s x, s' x⟫_ℝ := s.contMDiff.continuous.inner_bundle
    s'.contMDiff.continuous
  have ht : Continuous fun y ↦ ⟪t y, t' y⟫_ℝ := t.contMDiff.continuous.inner_bundle
    t'.contMDiff.continuous
  simp only [energyForm_ofSmooth, inner_toLp_ofSmooth, h]
  rw [integral_add (hint (cov₁.contMDiff_innerCovariantDerivative s.contMDiff
      s'.contMDiff).continuous ht)
      (hint hs (cov₂.contMDiff_innerCovariantDerivative t.contMDiff t'.contMDiff).continuous),
    integral_mul_prod (cov₁.innerCovariantDerivative s s') fun y ↦ ⟪t y, t' y⟫_ℝ,
    integral_mul_prod (fun x ↦ ⟪s x, s' x⟫_ℝ) (cov₂.innerCovariantDerivative t t')]

/-- A section `w` of `V ⊠ W` whose energy and squared `L²` norm are those of an external tensor
product of `a` and `b`, namely `Q(w) = Q(a) ‖[b]‖² + ‖[a]‖² Q(b)` and `‖[w]‖² = ‖[a]‖² ‖[b]‖²`, has
`H¹` norm at most `‖a‖_{H¹} ‖b‖_{H¹}`. This is the common step of the bounds on smooth and on
`H¹` sections. -/
private theorem norm_le_mul_of_energyForm_eq {w : (cov₁.externalTensor cov₂).SobolevH1}
    {a : cov₁.SobolevH1} {b : cov₂.SobolevH1}
    (hQ : energyForm w w = energyForm a a * ‖toLp cov₂ b‖ ^ 2 + ‖toLp cov₁ a‖ ^ 2 * energyForm b b)
    (hL : ‖toLp _ w‖ ^ 2 = ‖toLp cov₁ a‖ ^ 2 * ‖toLp cov₂ b‖ ^ 2) :
    ‖w‖ ≤ ‖a‖ * ‖b‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq_energyForm_add a,
    norm_sq_eq_energyForm_add b, norm_sq_eq_energyForm_add w, hQ, hL]
  -- `Q(a) ‖[b]‖² + ‖[a]‖² Q(b) + ‖[a]‖² ‖[b]‖² ≤ (Q(a) + ‖[a]‖²) (Q(b) + ‖[b]‖²)` since
  -- `Q(a) Q(b) ≥ 0`.
  nlinarith [mul_nonneg (energyForm_self_nonneg a) (energyForm_self_nonneg b)]

/-- The `H¹` norm of an external tensor product of smooth sections is at most the product of the
`H¹` norms. -/
private theorem norm_ofSmooth_externalTensor_le (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮J; G, W⟯) :
    ‖ofSmooth (cov₁.externalTensor cov₂) (s.externalTensor t)‖ ≤
      ‖ofSmooth cov₂ t‖ * ‖ofSmooth cov₁ s‖ := by
  refine (norm_le_mul_of_energyForm_eq cov₁ cov₂ ?_ ?_).trans_eq (mul_comm _ _)
  · rw [energyForm_ofSmooth_externalTensor, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  · rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth_externalTensor,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-! ### The tensor product of `H¹` sections -/

/-- The external tensor product with a fixed smooth section `s` of `V`, as a linear map from the
smooth sections of `W` to `H¹(V ⊠ W)`. -/
private def externalTensorRightₗ (s : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮J; G, W⟯ →ₗ[ℝ] (cov₁.externalTensor cov₂).SobolevH1 :=
  ofSmooth (cov₁.externalTensor cov₂) ∘ₗ
    { toFun t := s.externalTensor t
      map_add' t t' := ContMDiffSection.ext fun p ↦ by simp [ExternalTensor.tmul_add]
      map_smul' a t := ContMDiffSection.ext fun p ↦ by simp [ExternalTensor.tmul_smul] }

/-- The external tensor product with a fixed smooth section `s` of `V`, extended to `H¹(W)`. -/
private def externalTensorRight (s : Cₛ^∞⟮I; F, V⟯) :
    cov₂.SobolevH1 →L[ℝ] (cov₁.externalTensor cov₂).SobolevH1 :=
  (externalTensorRightₗ cov₁ cov₂ s).extendOfNorm (ofSmooth cov₂)

private theorem externalTensorRight_ofSmooth (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮J; G, W⟯) :
    externalTensorRight cov₁ cov₂ s (ofSmooth cov₂ t) =
      ofSmooth (cov₁.externalTensor cov₂) (s.externalTensor t) :=
  LinearMap.extendOfNorm_eq (denseRange_ofSmooth cov₂)
    ⟨_, fun t ↦ (norm_ofSmooth_externalTensor_le cov₁ cov₂ s t).trans_eq (mul_comm _ _)⟩ t

private theorem norm_externalTensorRight_le (s : Cₛ^∞⟮I; F, V⟯) :
    ‖externalTensorRight cov₁ cov₂ s‖ ≤ ‖ofSmooth cov₁ s‖ :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_ofSmooth cov₂) (norm_nonneg _)
    fun t ↦ (norm_ofSmooth_externalTensor_le cov₁ cov₂ s t).trans_eq (mul_comm _ _)

/-- The operators from `H¹(W)` to `H¹(V ⊠ W)` form a normed group. Stated here so that instance
search does not have to rebuild it through the completions. -/
local instance instNormedAddCommGroupExternalTensorRight :
    NormedAddCommGroup (cov₂.SobolevH1 →L[ℝ] (cov₁.externalTensor cov₂).SobolevH1) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operators from `H¹(W)` to `H¹(V ⊠ W)` form a normed space. -/
local instance instNormedSpaceExternalTensorRight :
    NormedSpace ℝ (cov₂.SobolevH1 →L[ℝ] (cov₁.externalTensor cov₂).SobolevH1) :=
  ContinuousLinearMap.toNormedSpace

/-- The external tensor product of a smooth section of `V` with `H¹(W)`, as a linear map in that
section. -/
private def externalTensorLeftₗ :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] cov₂.SobolevH1 →L[ℝ] (cov₁.externalTensor cov₂).SobolevH1 where
  toFun := externalTensorRight cov₁ cov₂
  map_add' s s' := ContinuousLinearMap.ext fun v ↦ induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun t ↦ by
      simp only [add_apply, externalTensorRight_ofSmooth, ← map_add]
      congr 1
      exact ContMDiffSection.ext fun p ↦ by simp [ExternalTensor.add_tmul]
  map_smul' a s := ContinuousLinearMap.ext fun v ↦ induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun t ↦ by
      simp only [smul_apply, externalTensorRight_ofSmooth, RingHom.id_apply,
        ← map_smul]
      congr 1
      exact ContMDiffSection.ext fun p ↦ by simp [ExternalTensor.smul_tmul']

/-- The **external tensor product of `H¹` sections**: the bounded bilinear map
`H¹(V) × H¹(W) → H¹(V ⊠ W)` extending `(s, t) ↦ s ⊗ t`, `(s ⊗ t)(x, y) = s x ⊗ t y`, from smooth
sections (`CovariantDerivative.SobolevH1.externalTensor_ofSmooth_ofSmooth`). -/
def externalTensor :
    cov₁.SobolevH1 →L[ℝ] cov₂.SobolevH1 →L[ℝ] (cov₁.externalTensor cov₂).SobolevH1 :=
  (externalTensorLeftₗ cov₁ cov₂).extendOfNorm (ofSmooth cov₁)

/-- On smooth sections the external tensor product of `H¹` sections is `(x, y) ↦ s x ⊗ t y`. -/
@[simp]
theorem externalTensor_ofSmooth_ofSmooth (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮J; G, W⟯) :
    externalTensor cov₁ cov₂ (ofSmooth cov₁ s) (ofSmooth cov₂ t) =
      ofSmooth (cov₁.externalTensor cov₂) (s.externalTensor t) := by
  rw [externalTensor, LinearMap.extendOfNorm_eq (denseRange_ofSmooth cov₁)
      ⟨1, fun s ↦ (norm_externalTensorRight_le cov₁ cov₂ s).trans_eq (one_mul _).symm⟩ s]
  exact externalTensorRight_ofSmooth cov₁ cov₂ s t

/-- **The value in `L²` of an external tensor product of `H¹` sections** is the pointwise tensor
`(x, y) ↦ [u] x ⊗ [v] y` of the values of the factors (`TauCeti.LpSection.prodTmul`), transported
from the product of the Riemannian volumes to the Riemannian volume of `M × N` along
`TauCeti.riemannianVolume_prod` (`TauCeti.LpSection.castₗᵢ`). -/
theorem toLp_externalTensor (u : cov₁.SobolevH1) (v : cov₂.SobolevH1) :
    toLp _ (externalTensor cov₁ cov₂ u v) =
      LpSection.castₗᵢ riemannianVolume_prod.symm
        (LpSection.prodTmul (toLp cov₁ u) (toLp cov₂ v)) := by
  simp only [← LpSection.prodTmulL_apply]
  induction u using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (LinearIsometryEquiv.continuous _ |>.comp' (by fun_prop))
  | h s =>
  induction v using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (LinearIsometryEquiv.continuous _ |>.comp' (by fun_prop))
  | h t =>
    rw [externalTensor_ofSmooth_ofSmooth, LpSection.prodTmulL_apply]
    refine LpSection.ext _ _ ?_
    simp only [LpSection.coeFn_castₗᵢ]
    rw [Filter.Eventually, ae_riemannianVolume_prod]
    have h₁ : ∀ᵐ p ∂(riemannianVolume I M).prod (riemannianVolume J N),
        toLp _ (ofSmooth (cov₁.externalTensor cov₂) (s.externalTensor t)) p =
          s.externalTensor t p := by
      rw [← riemannianVolume_prod]
      exact toLp_ofSmooth_ae_eq _
    filter_upwards [h₁, Measure.quasiMeasurePreserving_fst.ae (toLp_ofSmooth_ae_eq (cov := cov₁) s),
      Measure.quasiMeasurePreserving_snd.ae (toLp_ofSmooth_ae_eq (cov := cov₂) t),
      LpSection.coeFn_prodTmul (toLp cov₁ (ofSmooth cov₁ s)) (toLp cov₂ (ofSmooth cov₂ t))]
      with p h₁ h₂ h₃ h₄
    rw [h₁, h₄, ContMDiffSection.externalTensor_apply]
    exact congrArg₂ (fun a b ↦ (a ⊗ₜ[ℝ] b : ExternalTensor ℝ V W p)) h₂.symm h₃.symm

/-- **The representative in `L²` of an external tensor product of `H¹` sections** is, almost
everywhere on `M × N`, the pointwise tensor `(x, y) ↦ [u] x ⊗ [v] y` of the representatives of the
factors. -/
theorem toLp_externalTensor_ae_eq (u : cov₁.SobolevH1) (v : cov₂.SobolevH1) :
    ∀ᵐ p ∂riemannianVolume (I.prod J) (M × N), toLp _ (externalTensor cov₁ cov₂ u v) p =
      (toLp cov₁ u p.1 ⊗ₜ[ℝ] toLp cov₂ v p.2 : ExternalTensor ℝ V W p) := by
  rw [toLp_externalTensor]
  simp only [LpSection.coeFn_castₗᵢ]
  rw [Filter.Eventually, ae_riemannianVolume_prod]
  exact LpSection.coeFn_prodTmul _ _

/-- **The `L²` inner product of external tensor products of `H¹` sections** is the product of the
`L²` inner products of the factors: `⟪[u ⊗ v], [u' ⊗ v']⟫ = ⟪[u], [u']⟫ ⟪[v], [v']⟫`. -/
@[simp]
theorem inner_toLp_externalTensor (u u' : cov₁.SobolevH1) (v v' : cov₂.SobolevH1) :
    ⟪toLp _ (externalTensor cov₁ cov₂ u v), toLp _ (externalTensor cov₁ cov₂ u' v')⟫_ℝ =
      ⟪toLp cov₁ u, toLp cov₁ u'⟫_ℝ * ⟪toLp cov₂ v, toLp cov₂ v'⟫_ℝ := by
  rw [toLp_externalTensor, toLp_externalTensor, ← LpSection.inner_prodTmul]
  -- The two `L²` spaces are named so that their inner product structures are found by instance
  -- search before the transport is unified with the goal.
  exact LinearIsometryEquiv.inner_map_map (𝕜 := ℝ) (E := LpSection ℝ (ProjectiveTensor ℝ F G)
    (ExternalTensor ℝ V W) 2 ((riemannianVolume I M).prod (riemannianVolume J N)))
    (E' := LpSection ℝ (ProjectiveTensor ℝ F G)
    (ExternalTensor ℝ V W) 2 (riemannianVolume (I.prod J) (M × N))) _ _ _

/-- **The energy of external tensor products of `H¹` sections**:
`Q(u ⊗ v, u' ⊗ v') = Q(u, u') ⟪[v], [v']⟫ + ⟪[u], [u']⟫ Q(v, v')`, where `Q` are the energy forms
and `[·]` the values in `L²`. -/
@[simp]
theorem energyForm_externalTensor (u u' : cov₁.SobolevH1) (v v' : cov₂.SobolevH1) :
    energyForm (externalTensor cov₁ cov₂ u v) (externalTensor cov₁ cov₂ u' v') =
      energyForm u u' * ⟪toLp cov₂ v, toLp cov₂ v'⟫_ℝ +
        ⟪toLp cov₁ u, toLp cov₁ u'⟫_ℝ * energyForm v v' := by
  induction u using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h s =>
  induction u' using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h s' =>
  induction v using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h t =>
  induction v' using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h t' =>
    simp only [externalTensor_ofSmooth_ofSmooth]
    exact energyForm_ofSmooth_externalTensor cov₁ cov₂ s s' t t'

/-- **The `H¹` inner product of external tensor products of `H¹` sections**:
`⟪u ⊗ v, u' ⊗ v'⟫_{H¹} + ⟪[u ⊗ v], [u' ⊗ v']⟫`
`= ⟪u, u'⟫_{H¹} ⟪[v], [v']⟫ + ⟪[u], [u']⟫ ⟪v, v'⟫_{H¹}`.
On pure tensors, the squared norm of the intersection of `H¹(V) ⊗̂ L²(W)` and
`L²(V) ⊗̂ H¹(W)` is thus `‖u ⊗ v‖²_{H¹} + ‖[u ⊗ v]‖²_{L²}`, which lies between `‖u ⊗ v‖²_{H¹}` and
`2 ‖u ⊗ v‖²_{H¹}`. -/
theorem inner_externalTensor_add_inner_toLp (u u' : cov₁.SobolevH1) (v v' : cov₂.SobolevH1) :
    ⟪externalTensor cov₁ cov₂ u v, externalTensor cov₁ cov₂ u' v'⟫_ℝ +
        ⟪toLp _ (externalTensor cov₁ cov₂ u v), toLp _ (externalTensor cov₁ cov₂ u' v')⟫_ℝ =
      ⟪u, u'⟫_ℝ * ⟪toLp cov₂ v, toLp cov₂ v'⟫_ℝ + ⟪toLp cov₁ u, toLp cov₁ u'⟫_ℝ * ⟪v, v'⟫_ℝ := by
  have h := energyForm_externalTensor cov₁ cov₂ u u' v v'
  rw [energyForm_apply, energyForm_apply, energyForm_apply, inner_toLp_externalTensor] at h
  rw [inner_toLp_externalTensor]
  linear_combination h

/-- **The external tensor product of `H¹` sections is bounded**: `‖u ⊗ v‖_{H¹} ≤ ‖u‖_{H¹} ‖v‖_{H¹}`.
-/
theorem norm_externalTensor_le (u : cov₁.SobolevH1) (v : cov₂.SobolevH1) :
    ‖externalTensor cov₁ cov₂ u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine norm_le_mul_of_energyForm_eq cov₁ cov₂ ?_ ?_
  · rw [energyForm_externalTensor, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  · rw [← real_inner_self_eq_norm_sq, inner_toLp_externalTensor, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]

variable {cov₁ cov₂} in
/-- **External tensor products of eigensections give the product basis.** If the values of
`uᵢ ∈ H¹(V)` and `vⱼ ∈ H¹(W)` form Hilbert bases `b` of `L²(V)` and `b'` of `L²(W)`, then the value
of `uᵢ ⊗ vⱼ ∈ H¹(V ⊠ W)` is the vector `(i, j)` of the product basis `U ∘ (b ⊗ b')` of `L²(V ⊠ W)`,
where `U` sends `f ⊗ g` to `(x, y) ↦ f x ⊗ g y`. -/
theorem toLp_externalTensor_eq_mapₗᵢ_tensorProduct {ι κ : Type*}
    {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
    {b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))}
    {u : ι → cov₁.SobolevH1} {v : κ → cov₂.SobolevH1} (hu : ∀ i, toLp cov₁ (u i) = b i)
    (hv : ∀ j, toLp cov₂ (v j) = b' j) (p : ι × κ) :
    toLp _ (externalTensor cov₁ cov₂ (u p.1) (v p.2)) =
      (b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
        (LpSection.castₗᵢ riemannianVolume_prod.symm)) p := by
  simp [toLp_externalTensor, hu, hv, HilbertBasis.tensorProduct_apply',
    LpSection.completedTensorProdEquiv_coe_tmul]

end SobolevH1

end CovariantDerivative
