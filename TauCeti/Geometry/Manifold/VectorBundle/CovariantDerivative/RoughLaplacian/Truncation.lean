/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor

/-!
# Spectral truncation of the rough Laplacian on `H¹`

Let `V` be a vector bundle with a smooth fibre metric over a closed manifold `M` with a smooth
Riemannian metric, and `∇` a smooth metric connection on `V`. Let `b` be a Hilbert basis of
`L²(V)` whose vectors are the values `bᵢ = J uᵢ` of weak eigensections `uᵢ ∈ H¹(V)` of the rough
Laplacian `∇*∇`, with eigenvalues `μᵢ`, as provided by
`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`; here
`J : H¹(V) → L²(V)` is the value map. The shifted Laplacian `L = 1 + ∇*∇` has the eigenvalues
`μᵢ + 1` in this basis, and its *spectral truncation* at `R²` is the coordinate projection

`Π_R = b.projection {i | μᵢ + 1 ≤ R²}`.

This file shows that `Π_R` has finite rank and that every bounded operator `T` on `L²(V)` is
approximated by the finite-rank operators `T ∘ Π_R` in the operator norm from `H¹(V)`:

`‖T ∘ J - T ∘ Π_R ∘ J‖_{H¹ → X} ≤ ‖T‖ / R`

(`CovariantDerivative.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le`). In the
eigenbasis `‖w‖²_{H¹} = ∑ (μᵢ + 1) ⟪bᵢ, J w⟫²`
(`CovariantDerivative.SobolevH1.hasSum_norm_sq`), and the coordinates of `J w - Π_R (J w)` live on
the indices with `μᵢ + 1 > R²`.

## Products

Let `W → N` be a second such bundle with metric connection `∇²`, and give the external tensor
product `V ⊠ W` over `M × N` the product metric and the connection `∇¹ ⊠ ∇²`. The space
`L²(V ⊠ W)` is the completed tensor product `L²(V) ⊗̂ L²(W)` through the unitary `U` sending
`f ⊗ g` to `(x, y) ↦ f x ⊗ g y` (`TauCeti.LpSection.completedTensorProdEquiv`, transported to the
Riemannian volume of `M × N` along `TauCeti.riemannianVolume_prod`), so Hilbert bases `b` of
`L²(V)` and `b'` of `L²(W)` give the product basis `B = U ∘ (b ⊗ b')` of `L²(V ⊠ W)`.

* If `b` and `b'` consist of values of weak eigensections with eigenvalues `μᵢ` and `νⱼ`, only
  finitely many pairs satisfy `μᵢ + νⱼ + 1 ≤ C`
  (`CovariantDerivative.SobolevH1.finite_setOf_add_add_one_le`), because `μᵢ, νⱼ ≥ 0` and each
  factor has finitely many eigenvalues below `C`. So the product truncation
  `Π_R = B.projection {(i, j) | μᵢ + νⱼ + 1 ≤ R²}` has finite rank
  (`CovariantDerivative.SobolevH1.hasFiniteRange_projection_setOf_add_add_one_le`).
* If the eigensections are smooth sections `sᵢ` and `tⱼ`, with `∇*∇ sᵢ = μᵢ sᵢ` and
  `∇*∇ tⱼ = νⱼ tⱼ`, then `sᵢ ⊗ tⱼ` is a smooth eigensection of the rough Laplacian of `V ⊠ W` with
  eigenvalue `μᵢ + νⱼ` (`CovariantDerivative.smoothRoughLaplacian_externalTensor_of_eq_smul`), and
  hence, by Green's identity, a weak eigensection in `H¹(V ⊠ W)`
  (`SobolevH1.energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul`, in the namespace
  `CovariantDerivative`). Its value is `B (i, j)`
  (`CovariantDerivative.SobolevH1.toLp_externalTensor_eq_mapₗᵢ_tensorProduct`). So `B` is an
  eigenbasis of the rough Laplacian of `V ⊠ W`, `Π_R` is its spectral truncation at `R²`, and the
  truncation estimate holds on `H¹(V ⊠ W)`
  (`CovariantDerivative.SobolevH1.norm_comp_toLp_sub_comp_projection_tensorProduct_comp_toLp_le`).
  For the amplification `T = U (S ⊗ 1) U⁻¹` of a bounded operator `S` on `L²(V)`
  (`ContinuousLinearMap.rTensorCompletion`), `‖T‖ ≤ ‖S‖`
  (`ContinuousLinearMap.norm_rTensorCompletion_le`), so the error is at most `‖S‖ / R`, and
  likewise for `1 ⊗ S'` with `S'` on `L²(W)` (`ContinuousLinearMap.norm_lTensorCompletion_le`).

So the bounded amplified terms `S ⊗ 1` and `1 ⊗ S'` of an operator on `M × N`, such as the
smoothing remainders of the factors of an external product of two elliptic operators, are
approximated in the norm of `H¹(V ⊠ W) → L²(V ⊠ W)` by the finite-rank operators
`(S ⊗ 1) ∘ Π_R`, whose range is spanned by the images of finitely many products `sᵢ ⊗ tⱼ`.
Eigensections are smooth by elliptic regularity: for a Hermitian bundle over a manifold modelled on
`ℝⁿ`, the realization of `∇*∇` used here is its `H²` realization
(`SobolevH1.mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization`, in the namespace
`CovariantDerivative`), whose eigenvectors are classes of smooth eigensections
(`TauCeti.IsSectionClassicalElliptic.exists_toLp_eq_of_sectionChartSobolevRealization_eq_smul`).
These are the bundle versions of
`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le` and
`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_prod_comp_toLp_le` for functions.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9 (approximation of the product of two elliptic operators).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VI.5 (compact operators as norm limits of finite-rank operators).
-/

public section

open Bundle Filter MeasureTheory UniformSpace TensorProduct TauCeti TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace CovariantDerivative.SobolevH1

/-! ### One bundle -/

section Single

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRoughLaplacianTruncation :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable {ι : Type*} {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
  {u : ι → cov.SobolevH1} {μ : ι → ℝ}

/-- **Finiteness of the spectral truncation indices.** For a metric connection, if a Hilbert basis
`b` of `L²(V)` consists of the values of weak eigensections `uᵢ` of `∇*∇` with eigenvalues `μᵢ`,
then only finitely many indices satisfy `μᵢ + 1 ≤ C`. -/
theorem finite_setOf_add_one_le (hcov : cov.IsMetricCompatible) (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (C : ℝ) :
    {i | μ i + 1 ≤ C}.Finite :=
  (finite_setOf_le_of_orthonormal hcov (by simpa only [Function.comp_def, hu] using b.orthonormal)
    hμ (C - 1)).subset fun i (hi : μ i + 1 ≤ C) ↦ (by linarith : μ i ≤ C - 1)

/-- **The spectral truncation has finite rank.** For a metric connection, if a Hilbert basis `b`
of `L²(V)` consists of the values of weak eigensections `uᵢ` of `∇*∇` with eigenvalues `μᵢ`, then
the projection onto the `bᵢ` with `μᵢ + 1 ≤ C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_add_one_le (hcov : cov.IsMetricCompatible)
    (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (C : ℝ) :
    (b.projection {i | μ i + 1 ≤ C} :
      LpSection ℝ F V 2 (riemannianVolume I M) →ₗ[ℝ]
        LpSection ℝ F V 2 (riemannianVolume I M)).HasFiniteRange :=
  HilbertBasis.hasFiniteRange_projection _ _ (finite_setOf_add_one_le hcov hu hμ C)

/-- **The spectral truncation estimate in `H¹(V)`.** For a metric connection, let a Hilbert basis
`b` of `L²(V)` consist of the values of weak eigensections `uᵢ` of `∇*∇` with eigenvalues `μᵢ`, and
let `Π_R = b.projection {i | μᵢ + 1 ≤ R²}`. For every bounded operator `T` on `L²(V)`, every
`R ≥ 0` and every `w ∈ H¹(V)`, `R ‖T (J w) - T (Π_R (J w))‖ ≤ ‖T‖ ‖w‖_{H¹}`. -/
theorem mul_norm_apply_sub_apply_projection_le (hcov : cov.IsMetricCompatible)
    (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : LpSection ℝ F V 2 (riemannianVolume I M) →L[ℝ] X) {R : ℝ} (hR : 0 ≤ R)
    (w : cov.SobolevH1) :
    R * ‖T (toLp cov w) - T (b.projection {i | μ i + 1 ≤ R ^ 2} (toLp cov w))‖ ≤
      ‖T‖ * ‖w‖ := by
  have hμ₀ (i : ι) : 0 ≤ μ i :=
    nonneg_of_forall_energyForm_eq (hμ i) (by rw [hu]; exact b.orthonormal.ne_zero i)
  have hsub : T (toLp cov w) - T (b.projection {i | μ i + 1 ≤ R ^ 2} (toLp cov w)) =
      T (b.projection {i | μ i + 1 ≤ R ^ 2}ᶜ (toLp cov w)) := by
    simp [b.projection_compl]
  -- The coordinates of `w - Π_R w` live where `R² < μᵢ + 1`, and `‖w‖²_{H¹} = ∑ (μᵢ + 1) cᵢ²`.
  have hq : HasSum (fun i ↦ (μ i + 1) * ‖⟪b i, toLp cov w⟫_ℝ‖ ^ 2) (‖w‖ ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hasSum_norm_sq hcov hu hμ w
  have h := b.mul_norm_apply_projection_sq_le {i | μ i + 1 ≤ R ^ 2}ᶜ T (sq_nonneg R)
    (fun i hi ↦ le_of_lt (not_le.1 hi)) (fun i _ ↦ by linarith [hμ₀ i]) hq
  rw [hsub, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow]
  exact h

/-- **The spectral truncation estimate in the operator norm of `H¹(V) → X`.** For a metric
connection, let a Hilbert basis `b` of `L²(V)` consist of the values of weak eigensections `uᵢ`
of `∇*∇` with eigenvalues `μᵢ`, and let `Π_R = b.projection {i | μᵢ + 1 ≤ R²}`. For every bounded
operator `T` on `L²(V)` and `R > 0`, the finite-rank operator `T ∘ Π_R ∘ J` approximates `T ∘ J`,
where `J : H¹(V) → L²(V)` is the value map: `‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`. -/
theorem norm_comp_toLp_sub_comp_projection_comp_toLp_le (hcov : cov.IsMetricCompatible)
    (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : LpSection ℝ F V 2 (riemannianVolume I M) →L[ℝ] X) {R : ℝ} (hR : 0 < R) :
    ‖T ∘L toLp cov - T ∘L b.projection {i | μ i + 1 ≤ R ^ 2} ∘L toLp cov‖ ≤ ‖T‖ / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm _ R]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  exact mul_norm_apply_sub_apply_projection_le hcov hu hμ T hR.le w

/-- **Norm convergence of the spectral truncations.** For a metric connection, let a Hilbert basis
`b` of `L²(V)` consist of the values of weak eigensections `uᵢ` of `∇*∇` with eigenvalues `μᵢ`. For
every bounded operator `T` on `L²(V)`, the finite-rank operators
`T ∘ b.projection {i | μᵢ + 1 ≤ R²} ∘ J` converge to `T ∘ J` in the operator norm of `H¹(V) → X`
as `R → ∞`. -/
theorem tendsto_norm_comp_toLp_sub_comp_projection_comp_toLp (hcov : cov.IsMetricCompatible)
    (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : LpSection ℝ F V 2 (riemannianVolume I M) →L[ℝ] X) :
    Tendsto (fun R : ℝ ↦
        ‖T ∘L toLp cov - T ∘L b.projection {i | μ i + 1 ≤ R ^ 2} ∘L toLp cov‖) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ ContinuousLinearMap.opNorm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hR ↦
      norm_comp_toLp_sub_comp_projection_comp_toLp_le hcov hu hμ T hR)
    (tendsto_const_nhds.div_atTop tendsto_id)

end Single

end CovariantDerivative.SobolevH1

/-! ### External tensor products -/

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  {cov₁ : CovariantDerivative I F V} {cov₂ : CovariantDerivative J G W}
  [IsManifold I ∞ M] [T2Space M] [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [IsManifold J ∞ N] [T2Space N] [IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W J]
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- A smooth metric on the tangent bundle of `M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTruncationLeft :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of `N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTruncationRight :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

/-- **Products of smooth eigensections are smooth eigensections**: if `∇*∇ s = λ s` and
`∇*∇ t = μ t` for smooth sections `s` of `V` and `t` of `W`, then `∇*∇ (s ⊗ t) = (λ + μ) (s ⊗ t)`
for the external tensor product connection on `V ⊠ W` and the Levi-Civita connection of the
product metric. -/
theorem smoothRoughLaplacian_externalTensor_of_eq_smul {s : Cₛ^∞⟮I; F, V⟯}
    {t : Cₛ^∞⟮J; G, W⟯} {lam mu : ℝ}
    (hs : cov₁.smoothRoughLaplacian (leviCivitaConnection I M) s = lam • s)
    (ht : cov₂.smoothRoughLaplacian (leviCivitaConnection J N) t = mu • t) :
    (cov₁.externalTensor cov₂).smoothRoughLaplacian (leviCivitaConnection (I.prod J) (M × N))
        (s.externalTensor t) = (lam + mu) • s.externalTensor t :=
  ContMDiffSection.ext fun p ↦ by
    have hs' := congr($hs p.1)
    have ht' := congr($ht p.2)
    simp only [smoothRoughLaplacian_apply, ContMDiffSection.coe_smul, Pi.smul_apply] at hs' ht'
    have hst : ⇑(s.externalTensor t) = fun q ↦ (s q.1 ⊗ₜ[ℝ] t q.2 : ExternalTensor ℝ V W q) :=
      funext (ContMDiffSection.externalTensor_apply s t)
    simpa [hst] using roughLaplacian_externalTensor_tmul_of_eq_smul cov₁ cov₂ s.contMDiff
      t.contMDiff hs' ht'

namespace SobolevH1

variable [I.Boundaryless] [J.Boundaryless] [∀ x, FiniteDimensional ℝ (V x)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [IsContMDiffRiemannianBundle J ∞ G W] [IsContinuousRiemannianBundle G W]
  [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)]

variable {ι κ : Type*} {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
  {b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))} {μ : ι → ℝ} {ν : κ → ℝ}

omit [∀ x, FiniteDimensional ℝ (V x)] [∀ y, FiniteDimensional ℝ (W y)]
  [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)] in
/-- **Finiteness of the product spectral truncation indices.** For metric connections, if Hilbert
bases `b` of `L²(V)` and `b'` of `L²(W)` consist of the values of weak eigensections `uᵢ` and `vⱼ`
of the rough Laplacians, with eigenvalues `μᵢ` and `νⱼ`, then only finitely many pairs `(i, j)`
satisfy `μᵢ + νⱼ + 1 ≤ C`. -/
theorem finite_setOf_add_add_one_le (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible) {u : ι → cov₁.SobolevH1} {v : κ → cov₂.SobolevH1}
    (hu : ∀ i, toLp cov₁ (u i) = b i)
    (hμ : ∀ i z, energyForm (u i) z = μ i * ⟪toLp cov₁ (u i), toLp cov₁ z⟫_ℝ)
    (hv : ∀ j, toLp cov₂ (v j) = b' j)
    (hν : ∀ j z, energyForm (v j) z = ν j * ⟪toLp cov₂ (v j), toLp cov₂ z⟫_ℝ) (C : ℝ) :
    {p : ι × κ | μ p.1 + ν p.2 + 1 ≤ C}.Finite := by
  have hμ₀ (i : ι) : 0 ≤ μ i :=
    nonneg_of_forall_energyForm_eq (hμ i) (by rw [hu]; exact b.orthonormal.ne_zero i)
  have hν₀ (j : κ) : 0 ≤ ν j :=
    nonneg_of_forall_energyForm_eq (hν j) (by rw [hv]; exact b'.orthonormal.ne_zero j)
  -- Since `μᵢ, νⱼ ≥ 0`, a pair with `μᵢ + νⱼ + 1 ≤ C` has `μᵢ ≤ C` and `νⱼ ≤ C`.
  refine ((finite_setOf_le_of_orthonormal hcov₁
    (by simpa only [Function.comp_def, hu] using b.orthonormal) hμ C).prod
    (finite_setOf_le_of_orthonormal hcov₂
      (by simpa only [Function.comp_def, hv] using b'.orthonormal) hν C)).subset ?_
  rintro p (hp : μ p.1 + ν p.2 + 1 ≤ C)
  exact ⟨(by linarith [hν₀ p.2] : μ p.1 ≤ C), (by linarith [hμ₀ p.1] : ν p.2 ≤ C)⟩

omit [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)] in
/-- **The product spectral truncation has finite rank.** For metric connections, if Hilbert bases
`b` of `L²(V)` and `b'` of `L²(W)` consist of the values of weak eigensections `uᵢ` and `vⱼ` of the
rough Laplacians, with eigenvalues `μᵢ` and `νⱼ`, then in the product basis `U ∘ (b ⊗ b')` of
`L²(V ⊠ W)` the projection onto the vectors `(i, j)` with `μᵢ + νⱼ + 1 ≤ C` has finite rank. -/
theorem hasFiniteRange_projection_setOf_add_add_one_le (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible) {u : ι → cov₁.SobolevH1} {v : κ → cov₂.SobolevH1}
    (hu : ∀ i, toLp cov₁ (u i) = b i)
    (hμ : ∀ i z, energyForm (u i) z = μ i * ⟪toLp cov₁ (u i), toLp cov₁ z⟫_ℝ)
    (hv : ∀ j, toLp cov₂ (v j) = b' j)
    (hν : ∀ j z, energyForm (v j) z = ν j * ⟪toLp cov₂ (v j), toLp cov₂ z⟫_ℝ) (C : ℝ) :
    (((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
        (LpSection.castₗᵢ riemannianVolume_prod.symm))).projection
          {p | μ p.1 + ν p.2 + 1 ≤ C} :
      LpSection ℝ (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) 2
          (riemannianVolume (I.prod J) (M × N)) →ₗ[ℝ]
        LpSection ℝ (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) 2
          (riemannianVolume (I.prod J) (M × N))).HasFiniteRange :=
  HilbertBasis.hasFiniteRange_projection _ _
    (finite_setOf_add_add_one_le hcov₁ hcov₂ hu hμ hv hν C)

/-- **The spectral truncation estimate on an external tensor product.** For metric connections,
let smooth eigensections `sᵢ` of `V` and `tⱼ` of `W`, `∇*∇ sᵢ = μᵢ sᵢ` and `∇*∇ tⱼ = νⱼ tⱼ`, have
values forming Hilbert bases `b` of `L²(V)` and `b'` of `L²(W)`, and let
`Π_R = B.projection {(i, j) | μᵢ + νⱼ + 1 ≤ R²}` in the product basis `B = U ∘ (b ⊗ b')` of
`L²(V ⊠ W)`, the spectral truncation at `R²` of `1 + ∇*∇` for the connection `∇¹ ⊠ ∇²`. For every
bounded operator `T` on `L²(V ⊠ W)` and `R > 0`,

`‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`

in the operator norm from `H¹(V ⊠ W)`, where `J : H¹(V ⊠ W) → L²(V ⊠ W)` is the value map. -/
theorem norm_comp_toLp_sub_comp_projection_tensorProduct_comp_toLp_le
    (hcov₁ : cov₁.IsMetricCompatible) (hcov₂ : cov₂.IsMetricCompatible)
    {s : ι → Cₛ^∞⟮I; F, V⟯} {t : κ → Cₛ^∞⟮J; G, W⟯}
    (hs : ∀ i, toLp cov₁ (ofSmooth cov₁ (s i)) = b i)
    (hμ : ∀ i, cov₁.smoothRoughLaplacian (leviCivitaConnection I M) (s i) = μ i • s i)
    (ht : ∀ j, toLp cov₂ (ofSmooth cov₂ (t j)) = b' j)
    (hν : ∀ j, cov₂.smoothRoughLaplacian (leviCivitaConnection J N) (t j) = ν j • t j)
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (T : LpSection ℝ (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W) 2
      (riemannianVolume (I.prod J) (M × N)) →L[ℝ] X) {R : ℝ} (hR : 0 < R) :
    ‖T ∘L toLp (cov₁.externalTensor cov₂) -
        T ∘L ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm))).projection
            {p | μ p.1 + ν p.2 + 1 ≤ R ^ 2} ∘L toLp (cov₁.externalTensor cov₂)‖ ≤ ‖T‖ / R := by
  -- The products `sᵢ ⊗ tⱼ` are smooth eigensections of `V ⊠ W` whose values are the basis `B`.
  have hB (p : ι × κ) : toLp _ (ofSmooth (cov₁.externalTensor cov₂)
      ((s p.1).externalTensor (t p.2))) = (b.tensorProduct b').mapₗᵢ
        (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm)) p := by
    rw [← externalTensor_ofSmooth_ofSmooth]
    exact toLp_externalTensor_eq_mapₗᵢ_tensorProduct hs ht p
  -- The ascription `(· :)` elaborates the term before comparing it with the goal; elaborating it
  -- against the goal unfolds the product basis and exhausts the heartbeat limit.
  exact (norm_comp_toLp_sub_comp_projection_comp_toLp_le (hcov₁.externalTensor hcov₂)
    (μ := fun p ↦ μ p.1 + ν p.2) hB
    (fun p ↦ energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul
      (hcov₁.externalTensor hcov₂) (smoothRoughLaplacian_externalTensor_of_eq_smul (hμ p.1)
        (hν p.2))) T hR :)

end SobolevH1

end CovariantDerivative
